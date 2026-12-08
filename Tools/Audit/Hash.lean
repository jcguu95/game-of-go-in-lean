import Init

/-! Streaming SHA-256 for audit provenance. No external hashing program is used.
These digests identify artifacts; they do not substitute for Lean proofs. -/
namespace GoFormal.Audit.Hash

private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotate (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> UInt32.ofNat n) ||| (x <<< UInt32.ofNat (32 - n))

private def compress (state : Array UInt32) (block : ByteArray) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := #[]
  for i in [0:16] do
    let mut word : UInt32 := 0
    for j in [0:4] do
      word := (word <<< 8) ||| UInt32.ofNat block[i * 4 + j]!.toNat
    words := words.push word
  for i in [16:64] do
    let a := words[i - 15]!
    let b := words[i - 2]!
    let s0 := rotate a 7 ^^^ rotate a 18 ^^^ (a >>> 3)
    let s1 := rotate b 17 ^^^ rotate b 19 ^^^ (b >>> 10)
    words := words.push (words[i - 16]! + s0 + words[i - 7]! + s1)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [0:64] do
    let s1 := rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25
    let choice := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + s1 + choice + constants[i]! + words[i]!
    let s0 := rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + majority
    h := g; g := f; f := e; e := d + t1
    d := c; c := b; b := a; a := t1 + t2
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
           state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

structure State where
  words : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                           0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  tail : ByteArray := ByteArray.empty
  bytes : Nat := 0

 def update (state : State) (input : ByteArray) : State := Id.run do
  let buffer := state.tail ++ input
  let mut words := state.words
  let blocks := buffer.size / 64
  for i in [0:blocks] do
    words := compress words (buffer.extract (i * 64) ((i + 1) * 64))
  return {words, tail := buffer.extract (blocks * 64) buffer.size,
          bytes := state.bytes + input.size}

private def hex (x : UInt32) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut result := ""
  for i in [0:8] do
    result := result.push digits[(x.toNat / 16 ^ (7 - i)) % 16]!
  return result

 def finish (state : State) : String := Id.run do
  let mut tail := state.tail.push 0x80
  while tail.size % 64 != 56 do
    tail := tail.push 0
  let bits := state.bytes * 8
  for i in [0:8] do
    tail := tail.push (UInt8.ofNat (bits / 256 ^ (7 - i)))
  let mut words := state.words
  for i in [0:tail.size / 64] do
    words := compress words (tail.extract (i * 64) ((i + 1) * 64))
  return String.join (words.toList.map hex)

 def digest (input : ByteArray) : String := finish (update {} input)

private partial def consume (handle : IO.FS.Handle) (state : State) : IO State := do
  let bytes ← handle.read (1024 * 1024)
  if bytes.size == 0 then return state
  consume handle (update state bytes)

 def file (path : System.FilePath) : IO String :=
  IO.FS.withFile path .read fun handle => do
    return finish (← consume handle {})

end GoFormal.Audit.Hash
