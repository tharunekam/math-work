import Mathlib

noncomputable section

namespace Erdos132.FourEdgeObstructions

abbrev Site := Fin 12
abbrev Chart := List (List Nat)

def sq (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

def code (chart : Chart) (i j : Site) : Option Nat :=
  if i = j then none else some ((chart.getD i.val []).getD j.val 0)

def readSquared (x : Nat → ℝ) : Option Nat → ℝ
  | none => 0
  | some k => x k

def entry (chart : Chart) (x : Nat → ℝ) (i j : Site) : ℝ :=
  readSquared x (code chart i j)

def recode (f : Fin 6 → Fin 6) (k : Nat) : Nat :=
  if h : k < 6 then (f ⟨k,h⟩).val else k

private theorem read_map (x : Nat → ℝ) (f : Nat → Nat) (c : Option Nat) :
    readSquared x (c.map f) = readSquared (fun k => x (f k)) c := by
  cases c <;> rfl

def Impossible (chart : Chart) : Prop :=
  ∀ (x : Nat → ℝ) (p : Site → ℝ × ℝ),
    (∀ i, i < 6 → 0 < x i) →
    (∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j) →
    (∀ i j, sq (p i) (p j) = entry chart x i j) → False

theorem impossible_of_relabelling {old new : Chart} (sites : Site → Site)
    (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (hc : ∀ i j, (code new i j).map (recode f) = code old (sites i) (sites j))
    (hn : Impossible new) : Impossible old := by
  intro x p hpos hdiff h
  apply hn (fun k => x (recode f k)) (fun i => p (sites i))
  · intro i hi
    simpa only [recode, dif_pos hi] using hpos _ (f ⟨i,hi⟩).isLt
  · intro i j hi hj hne
    have hnval : (f ⟨i,hi⟩).val ≠ (f ⟨j,hj⟩).val := by
      intro he
      exact hne (congrArg Fin.val (hf (Fin.ext he)))
    simpa only [recode, dif_pos hi, dif_pos hj] using
      hdiff _ _ (f ⟨i,hi⟩).isLt (f ⟨j,hj⟩).isLt hnval
  · intro i j
    rw [h]
    change readSquared x (code old (sites i) (sites j)) =
      readSquared (fun k => x (recode f k)) (code new i j)
    rw [← hc i j, read_map]

def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * e * i + b * f * g + c * d * h - a * f * h - b * d * i - c * e * g

def gram (e : Site → Site → ℝ) (i j : Site) : ℝ :=
  e 0 i + e 0 j - e i j

def minor (e : Site → Site → ℝ) (a b c u v w : Site) : ℝ :=
  det3 (gram e a u) (gram e a v) (gram e a w)
       (gram e b u) (gram e b v) (gram e b w)
       (gram e c u) (gram e c v) (gram e c w)

private theorem planar_det
    (a b c u v w : ℝ × ℝ) :
    det3 (2*(a.1*u.1+a.2*u.2)) (2*(a.1*v.1+a.2*v.2)) (2*(a.1*w.1+a.2*w.2))
         (2*(b.1*u.1+b.2*u.2)) (2*(b.1*v.1+b.2*v.2)) (2*(b.1*w.1+b.2*w.2))
         (2*(c.1*u.1+c.2*u.2)) (2*(c.1*v.1+c.2*v.2)) (2*(c.1*w.1+c.2*w.2)) = 0 := by
  unfold det3
  ring

private def offset (a b : ℝ × ℝ) : ℝ × ℝ :=
  (b.1-a.1, b.2-a.2)

private theorem physical_gram (p : Site → ℝ × ℝ) (i j : Site) :
    gram (fun a b => sq (p a) (p b)) i j =
    2*((offset (p 0) (p i)).1 * (offset (p 0) (p j)).1 +
       (offset (p 0) (p i)).2 * (offset (p 0) (p j)).2) := by
  unfold gram sq offset
  ring

theorem necessary (p : Site → ℝ × ℝ) (e : Site → Site → ℝ)
    (he : ∀ i j, sq (p i) (p j) = e i j) (a b c u v w : Site) :
    minor e a b c u v w = 0 := by
  have heq : e = fun i j => sq (p i) (p j) := by
    funext i j
    exact (he i j).symm
  rw [heq]
  unfold minor
  simp only [physical_gram]
  exact planar_det (offset (p 0) (p a)) (offset (p 0) (p b)) (offset (p 0) (p c))
    (offset (p 0) (p u)) (offset (p 0) (p v)) (offset (p 0) (p w))

end Erdos132.FourEdgeObstructions
