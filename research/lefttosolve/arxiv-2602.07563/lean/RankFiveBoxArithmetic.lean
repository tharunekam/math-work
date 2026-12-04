import RankFiveBoxData
import RankFiveBoxSeparator

namespace WastlundRankFiveBoxArithmetic

open WastlundRankFiveBoxData WastlundRankFiveBoxSeparator

abbrev Dim := Fin 11
abbrev Spec := Fin 22
abbrev Source := Dim → Dim → Dim → ℤ
abbrev Final := Dim → Dim → Spec → ℤ

def lookup {l : ℕ} (c : Tensor) (p q : Dim) (k : Fin l) : ℤ :=
  ((c.getD p.val #[]).getD q.val #[]).getD k.val 0

def entry {l : ℕ} (M : Block) (p : Fin l) (i : Dim) : ℤ :=
  (M.getD p.val #[]).getD i.val 0

def shiftX (X : Block) (f : Source) : Source :=
  fun p j k => ∑ i, entry X p i * f i j k

def shiftY (Y : Block) (f : Source) : Source :=
  fun p q k => ∑ j, entry Y q j * f p j k

def shiftW (W : Block) (f : Source) : Final :=
  fun p q t => ∑ k, entry W t k * f p q k

def accepted (f : Final) : Prop :=
  ∀ p q : Dim, mass (List.ofFn fun t : Fin 21 => f p q t.succ) < f p q 0

instance (f : Final) : Decidable (accepted f) := by
  unfold accepted
  infer_instance

end WastlundRankFiveBoxArithmetic
