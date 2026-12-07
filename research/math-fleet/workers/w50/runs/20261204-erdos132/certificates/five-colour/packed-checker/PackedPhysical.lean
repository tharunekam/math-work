import PackedSound
import PackedCaseCore
import PatternSoundness

namespace Erdos132.IntegerHitting.Expr
noncomputable def packedReal (x : Nat → ℝ) : Erdos132.IntegerHitting.Expr → ℝ
  | .lit c => c
  | .var i => x i
  | .add f g => f.packedReal x + g.packedReal x
  | .sub f g => f.packedReal x - g.packedReal x
  | .mul f g => f.packedReal x * g.packedReal x

theorem packedReal_eq (x : Nat → ℝ) (f : Erdos132.IntegerHitting.Expr) :
    f.packedReal x = Erdos132.FiveColourPacking.circuit x f := by
  induction f <;> simp_all only [packedReal,Erdos132.FiveColourPacking.circuit]
end Erdos132.IntegerHitting.Expr

namespace Erdos132.FiveColourPacking.Physical
open Erdos132.FiveColourPacking Erdos132.IntegerGram
open Erdos132.IntegerHitting (Expr)
open Erdos132.ReflectedPattern (Certificate Factor WeightedMinor vertex digit)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.MixedGram (entry det3 minor_zero)

theorem eval_determinant (m : Fin 3 → Fin 3 → Expr) (X : ℕ → ℝ) :
    (determinant m).packedReal X = det3 (fun i j => (m i j).packedReal X) := by
  rfl

theorem eval_minor {d : ℕ → ℕ → Expr} {p : ℕ → Plane} {c : ℝ} (X : ℕ → ℝ)
    (h : ∀ i j, (d i j).packedReal X = c*sqDist (p i) (p j)) (code : ℕ) :
    (minor d code).packedReal X=0 := by
  let o := p (vertex code 0)
  let r (i : Fin 3) := p (vertex code (i.val+1))
  let s (j : Fin 3) := p (vertex code (j.val+4))
  have scale (i j : Fin 3) : c*sqDist o (r i)+c*sqDist o (s j)-c*sqDist (r i) (s j) =
      c*entry o (r i) (s j) := by unfold entry; ring
  rw [minor,eval_determinant]
  simp only [Expr.packedReal,h]
  change det3 (fun i j => c*sqDist o (r i)+c*sqDist o (s j)-c*sqDist (r i) (s j))=0
  simp only [scale]
  calc
    _ = c^3 * det3 (fun i j => entry o (r i) (s j)) := by unfold det3; ring
    _ = 0 := by rw [minor_zero,mul_zero]

theorem eval_rhs {d : ℕ → ℕ → Expr} {p : ℕ → Plane} {c : ℝ} (X : ℕ → ℝ)
    (h : ∀ i j, (d i j).packedReal X = c*sqDist (p i) (p j)) (ts : List WeightedMinor) :
    (rhs d ts).packedReal X=0 := by
  induction ts with
  | nil => simp [rhs,Expr.packedReal]
  | cons t ts ih =>
    obtain ⟨q,w⟩ := t
    simp only [rhs,Expr.packedReal,eval_minor X h q,ih,mul_zero,add_zero]

noncomputable def normalized {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h : i+1 < k then (x 0)⁻¹*x ⟨i+1,h⟩ else 0

private theorem normalize_var {k : ℕ} [NeZero k] (x : Fin k → ℝ) (nz : x 0 ≠ 0)
    (a : Fin k) : (colourVar a.val).packedReal (normalized x)=(x 0)⁻¹*x a := by
  by_cases hz : a.val=0
  · have gg : a=0 := Fin.ext hz
    simp [gg,colourVar,Expr.packedReal,nz]
  · have addback : a.val-1+1=a.val := by omega
    simp [colourVar,hz,Expr.packedReal,normalized,addback,a.isLt]

def label {n k : ℕ} [NeZero k] (word : ℕ) (i j : Fin n) : Fin k :=
  Fin.ofNat k (digit n word i.val j.val)

theorem excludes {n k : ℕ} [NeZero n] [NeZero k] (s : Certificate) (ok : caseChecked n k s=true)
    (p : Fin n → Plane) (x : Fin k → ℝ) (inj : Function.Injective x) (nz : ∀ c, x c ≠ 0)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (label s.word i j)) : False := by
  obtain ⟨valid,identity⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨scale,factors⟩ := Bool.and_eq_true_iff.mp valid
  let X := normalized x
  let c := (x 0)⁻¹
  have cne : c ≠ 0 := inv_ne_zero (nz 0)
  have read_colour (a : Fin k) : (colourVar a.val).packedReal X=c*x a := normalize_var x (nz 0) a
  let pt (i : ℕ) := p (Fin.ofNat n i)
  have physical (i j : ℕ) : (entryTable n k s.word i j).packedReal X=c*sqDist (pt i) (pt j) := by
    let a := Fin.ofNat n i
    let b := Fin.ofNat n j
    change (if a.val=b.val then Expr.lit 0 else
      colourVar (digit n s.word a.val b.val % k)).packedReal X = c*sqDist (p a) (p b)
    by_cases eq : a=b
    · rw [eq,if_pos rfl]
      simp [Expr.packedReal,sqDist]
    · rw [if_neg (fun e => eq (Fin.ext e))]
      change (colourVar (label s.word a b).val).packedReal X=_
      rw [read_colour]
      congr 1
      rcases lt_or_gt_of_ne eq with lt|gt
      · exact (edge a b lt).symm
      · have swap : label s.word a b = label s.word b a := by
          simp only [label,digit,min_comm a.val b.val,max_comm a.val b.val]
        rw [swap,←edge b a gt]
        exact congrArg (fun z : ℝ => z^2) (dist_comm (p b) (p a))
  have fnz (f : Factor) (hf : f ∈ s.factors) : (factor f).packedReal X≠0 := by
    obtain ⟨ha,hb⟩ := of_decide_eq_true (List.all_eq_true.mp factors f hf)
    let a : Fin k := ⟨f.1,ha⟩
    by_cases zero : f.2=0
    · rw [factor,if_pos zero,read_colour a]
      exact mul_ne_zero cne (nz a)
    · obtain ⟨hb,ne⟩ := hb.resolve_left zero
      let b : Fin k := ⟨f.2-1,hb⟩
      rw [factor,if_neg zero,Expr.packedReal,read_colour a,read_colour b,←mul_sub]
      exact mul_ne_zero cne (sub_ne_zero.mpr (fun eq => ne (congrArg Fin.val (inj eq))))
  have pnz (fs : List Factor) (all : ∀ f ∈ fs, (factor f).packedReal X≠0) : (product fs).packedReal X≠0 := by
    induction fs with
    | nil => simp [product,Expr.packedReal]
    | cons f fs ih =>
      exact mul_ne_zero (all f (.head _)) (ih (fun g hg => all g (.tail _ hg)))
  have h : (expression n k s).packedReal X=0 := by
    rw [Expr.packedReal_eq]
    exact trial_sound _ identity X
  change (s.scale : ℝ)*(product s.factors).packedReal X-(rhs _ s.terms).packedReal X=0 at h
  rw [eval_rhs X physical,sub_zero] at h
  have snz : s.scale ≠ 0 := of_decide_eq_true scale
  exact (mul_ne_zero (by exact_mod_cast snz) (pnz s.factors fnz)) h

theorem excludes_realization {n k : ℕ} [NeZero n] [NeZero k] (s : Certificate)
    (ok : caseChecked n k s=true) (p : Fin n → Plane) (hp : Function.Injective p)
    (x : Fin k → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (label s.word i j))
    (hits : ∀ c, ∃ i j, i < j ∧ label s.word i j = c) : False :=
  excludes s ok p x hx (Erdos132.PatternSoundness.colour_ne_zero p hp _ x edge hits) edge

end Erdos132.FiveColourPacking.Physical
#print axioms Erdos132.FiveColourPacking.Physical.excludes_realization
