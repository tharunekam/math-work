import IntegerHittingSoundness
import IntegerGramCore
import PatternSoundness

namespace Erdos132.IntegerGram
open Erdos132.IntegerHitting (Expr)
open Erdos132.ReflectedPattern (Certificate Factor WeightedMinor vertex digit)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.MixedGram (entry det3 minor_zero)

theorem eval_determinant (m : Fin 3 → Fin 3 → Expr) (X : ℕ → ℝ) :
    (determinant m).real X = det3 (fun i j => (m i j).real X) := by
  rfl

theorem eval_minor {d : ℕ → ℕ → Expr} {p : ℕ → Plane} {c : ℝ} (X : ℕ → ℝ)
    (h : ∀ i j, (d i j).real X = c*sqDist (p i) (p j)) (code : ℕ) :
    (minor d code).real X=0 := by
  let o := p (vertex code 0)
  let r (i : Fin 3) := p (vertex code (i.val+1))
  let s (j : Fin 3) := p (vertex code (j.val+4))
  have scale (i j : Fin 3) : c*sqDist o (r i)+c*sqDist o (s j)-c*sqDist (r i) (s j) =
      c*entry o (r i) (s j) := by unfold entry; ring
  rw [minor,eval_determinant]
  simp only [Expr.real,h]
  change det3 (fun i j => c*sqDist o (r i)+c*sqDist o (s j)-c*sqDist (r i) (s j))=0
  simp only [scale]
  calc
    _ = c^3 * det3 (fun i j => entry o (r i) (s j)) := by unfold det3; ring
    _ = 0 := by rw [minor_zero,mul_zero]

theorem eval_rhs {d : ℕ → ℕ → Expr} {p : ℕ → Plane} {c : ℝ} (X : ℕ → ℝ)
    (h : ∀ i j, (d i j).real X = c*sqDist (p i) (p j)) (ts : List WeightedMinor) :
    (rhs d ts).real X=0 := by
  induction ts with
  | nil => simp [rhs,Expr.real]
  | cons t ts ih =>
    obtain ⟨q,w⟩ := t
    simp only [rhs,Expr.real,eval_minor X h q,ih,mul_zero,add_zero]

noncomputable def normalized {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h : i+1 < k then (x 0)⁻¹*x ⟨i+1,h⟩ else 0

private theorem normalize_var {k : ℕ} [NeZero k] (x : Fin k → ℝ) (nz : x 0 ≠ 0)
    (a : Fin k) : (colourVar a.val).real (normalized x)=(x 0)⁻¹*x a := by
  by_cases hz : a.val=0
  · have gg : a=0 := Fin.ext hz
    simp [gg,colourVar,Expr.real,nz]
  · have addback : a.val-1+1=a.val := by omega
    simp [colourVar,hz,Expr.real,normalized,addback,a.isLt]

def label {n k : ℕ} [NeZero k] (word : ℕ) (i j : Fin n) : Fin k :=
  Fin.ofNat k (digit n word i.val j.val)

theorem excludes {n k : ℕ} [NeZero n] [NeZero k] (s : Certificate) (ok : checked n k s=true)
    (p : Fin n → Plane) (x : Fin k → ℝ) (inj : Function.Injective x) (nz : ∀ c, x c ≠ 0)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (label s.word i j)) : False := by
  obtain ⟨valid,identity⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨scale,factors⟩ := Bool.and_eq_true_iff.mp valid
  let X := normalized x
  let c := (x 0)⁻¹
  have cne : c ≠ 0 := inv_ne_zero (nz 0)
  have read_colour (a : Fin k) : (colourVar a.val).real X=c*x a := normalize_var x (nz 0) a
  let pt (i : ℕ) := p (Fin.ofNat n i)
  have physical (i j : ℕ) : (entryTable n k s.word i j).real X=c*sqDist (pt i) (pt j) := by
    let a := Fin.ofNat n i
    let b := Fin.ofNat n j
    change (if a.val=b.val then Expr.lit 0 else
      colourVar (digit n s.word a.val b.val % k)).real X = c*sqDist (p a) (p b)
    by_cases eq : a=b
    · rw [eq,if_pos rfl]
      simp [Expr.real,sqDist]
    · rw [if_neg (fun e => eq (Fin.ext e))]
      change (colourVar (label s.word a b).val).real X=_
      rw [read_colour]
      congr 1
      rcases lt_or_gt_of_ne eq with lt|gt
      · exact (edge a b lt).symm
      · have swap : label s.word a b = label s.word b a := by
          simp only [label,digit,min_comm a.val b.val,max_comm a.val b.val]
        rw [swap,←edge b a gt]
        exact congrArg (fun z : ℝ => z^2) (dist_comm (p b) (p a))
  have fnz (f : Factor) (hf : f ∈ s.factors) : (factor f).real X≠0 := by
    obtain ⟨ha,hb⟩ := of_decide_eq_true (List.all_eq_true.mp factors f hf)
    let a : Fin k := ⟨f.1,ha⟩
    by_cases zero : f.2=0
    · rw [factor,if_pos zero,read_colour a]
      exact mul_ne_zero cne (nz a)
    · obtain ⟨hb,ne⟩ := hb.resolve_left zero
      let b : Fin k := ⟨f.2-1,hb⟩
      rw [factor,if_neg zero,Expr.real,read_colour a,read_colour b,←mul_sub]
      exact mul_ne_zero cne (sub_ne_zero.mpr (fun eq => ne (congrArg Fin.val (inj eq))))
  have pnz (fs : List Factor) (all : ∀ f ∈ fs, (factor f).real X≠0) : (product fs).real X≠0 := by
    induction fs with
    | nil => simp [product,Expr.real]
    | cons f fs ih =>
      exact mul_ne_zero (all f (.head _)) (ih (fun g hg => all g (.tail _ hg)))
  have h := (expression n k s).checked_sound identity X
  change (s.scale : ℝ)*(product s.factors).real X-(rhs _ s.terms).real X=0 at h
  rw [eval_rhs X physical,sub_zero] at h
  have snz : s.scale ≠ 0 := of_decide_eq_true scale
  exact (mul_ne_zero (by exact_mod_cast snz) (pnz s.factors fnz)) h

theorem excludes_realization {n k : ℕ} [NeZero n] [NeZero k] (s : Certificate)
    (ok : checked n k s=true) (p : Fin n → Plane) (hp : Function.Injective p)
    (x : Fin k → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (label s.word i j))
    (hits : ∀ c, ∃ i j, i < j ∧ label s.word i j = c) : False :=
  excludes s ok p x hx (Erdos132.PatternSoundness.colour_ne_zero p hp _ x edge hits) edge

end Erdos132.IntegerGram
#print axioms Erdos132.IntegerGram.excludes_realization
