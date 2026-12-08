import GoFormal.FastBoard
import GoFormal.SankoFrame

namespace GoFormal.SankoFrame
variable {rows cols : Nat}

def Frame.fastAfterStone (f : Frame rows cols) (p : Point rows cols) : Board rows cols :=
  f.board.fastPlaceAndCapture f.toMove p

theorem Frame.fastAfterStone_eq (f : Frame rows cols) (p : Point rows cols) :
    f.fastAfterStone p = f.afterStone p := f.board.fastPlaceAndCapture_eq f.toMove p

def Frame.fastAfterStoneFrame (f : Frame rows cols) (p : Point rows cols) : Frame rows cols :=
  ⟨f.fastAfterStone p, f.toMove.other, 0⟩

theorem Frame.fastAfterStoneFrame_eq (f : Frame rows cols) (p : Point rows cols) :
    f.fastAfterStoneFrame p = f.afterStoneFrame p :=
  Frame.eq_of_fields (f.fastAfterStone_eq p) rfl rfl

def Frame.FastStonePossible (f : Frame rows cols) (p : Point rows cols) : Prop :=
  f.board p = none ∧ ((f.fastAfterStone p).fastLiberties
    ((f.fastAfterStone p).fastComponent p)).Nonempty

instance (f : Frame rows cols) (p : Point rows cols) : Decidable (f.FastStonePossible p) := by
  unfold Frame.FastStonePossible
  infer_instance

theorem Frame.fastStonePossible_iff (f : Frame rows cols) (p : Point rows cols) :
    f.FastStonePossible p ↔ f.StonePossible p := by
  simp only [Frame.FastStonePossible, Frame.StonePossible, Frame.fastAfterStone_eq,
    Board.fastComponent_eq, Board.fastLiberties_eq]

#print axioms Frame.fastStonePossible_iff
end GoFormal.SankoFrame
