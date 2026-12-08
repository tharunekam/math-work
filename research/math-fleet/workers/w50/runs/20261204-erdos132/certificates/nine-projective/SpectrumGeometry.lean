import SpectrumDimensions
import ReflectedGramSoundness

namespace Erdos132.ReflectedSpectrum

open Erdos132.ReflectedSparse (Poly eval eval_mul eval_add eval_constant eval_sub eval_zero)
open Erdos132.ReflectedPattern (Factor primeKey product factor table minor eval_minor_zero)
open Erdos132.PlanarGram (Plane sqDist)

def Vanishes (X : ℕ → ℝ) (bank : List Poly) : Prop := ∀ p ∈ bank, eval X p=0

private theorem get_zero {X : ℕ → ℝ} {bank : List Poly} (h : Vanishes X bank) (i : ℕ) :
    eval X (bank.getD i [])=0 := by
  induction bank generalizing i with
  | nil => cases i <;> rfl
  | cons p ps ih =>
    cases i with
    | zero => exact h p (.head _)
    | succ i =>
      exact ih (fun q hq => h q (.tail _ hq)) i

private theorem weighted_zero (X : ℕ → ℝ) (bank : List Poly) (zero : Vanishes X bank)
    (terms : List (ℕ × Poly)) : eval X (weighted bank terms)=0 := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,w⟩ := t
    simp only [weighted,eval_add,eval_mul,get_zero zero,ih,mul_zero,add_zero]

private theorem factors_nonzero (X : ℕ → ℝ) (factors : List Factor)
    (h : ∀ f∈factors,eval X (factor primeKey f)≠0) :
    eval X (product primeKey factors)≠0 := by
  induction factors with
  | nil => simp [product,eval_constant]
  | cons f fs ih =>
    rw [product,eval_mul]
    exact mul_ne_zero (h f (.head _)) (ih (fun g hg => h g (.tail _ hg)))

theorem Equation.forced {e : Equation} {bank : List Poly} {X : ℕ → ℝ}
    (valid : e.checked bank=true) (zero : Vanishes X bank)
    (nz : ∀ f∈e.nonzeroFactors,eval X (factor primeKey f)≠0) : eval X e.target=0 := by
  obtain ⟨scale,identity⟩ := Bool.and_eq_true_iff.mp valid
  have nonzero : e.scale≠0 := of_decide_eq_true scale
  have c : (e.scale:ℝ)≠0 := by exact_mod_cast nonzero
  have h := eval_zero X identity
  rw [eval_sub,eval_mul,eval_mul,eval_constant,weighted_zero X bank zero,sub_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left c)).resolve_right
    (factors_nonzero X e.nonzeroFactors nz)

theorem chain_forces {bank : List Poly} {X : ℕ → ℝ} {rows : List Equation}
    (valid : chain bank rows=true) (zero : Vanishes X bank)
    (nz : ∀ e∈rows, ∀ f∈e.nonzeroFactors,eval X (factor primeKey f)≠0) :
    ∀ e∈rows, eval X e.target=0 := by
  induction rows generalizing bank with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp valid
    have first := Equation.forced now zero (nz r (.head _))
    have extended : Vanishes X (r.target::bank) := by
      intro v hv
      rcases List.mem_cons.mp hv with eq|mem
      · simpa only [eq] using first
      · exact zero v mem
    intro e he
    rcases List.mem_cons.mp he with eq|mem
    · simpa only [eq] using first
    · exact ih later extended (fun t ht => nz t (.tail _ ht)) e mem

theorem System.consequencesFrom {n : ℕ} {s : System} {prior : List Poly}
    (valid : s.checkedFrom n prior=true)
    (X : ℕ → ℝ) (p : ℕ → Plane)
    (initial : Vanishes X prior)
    (edge : ∀ i j,eval X (table n s.palette s.word i j)=sqDist (p i) (p j))
    (nz : ∀ e∈s.equations,∀ f∈e.nonzeroFactors,eval X (factor primeKey f)≠0) :
    ∀ e∈s.equations,eval X e.target=0 := by
  apply chain_forces (Bool.and_eq_true_iff.mp valid).2 _ nz
  intro v hv
  rcases List.mem_append.mp hv with old | fresh
  · exact initial v old
  · obtain ⟨code,_,rfl⟩ := List.mem_map.mp fresh
    exact eval_minor_zero X _ p edge code


open Erdos132.ReflectedSparse (indeterminate eval_variable monomial_prime)
open Erdos132.ReflectedPattern (assign colour digit)
private theorem all_primes : ∀ c : Fin 8, Nat.Prime (primeKey c.val) := by decide
private theorem distinct_keys :
    ∀ c d : Fin 8, primeKey c.val = primeKey d.val → c=d := by decide

private theorem key_prime {k : ℕ} (hk : k ≤ 8) (c : Fin k) :
    Nat.Prime (primeKey c.val) := all_primes ⟨c.val,lt_of_lt_of_le c.isLt hk⟩

private theorem key_inj {k : ℕ} (hk : k ≤ 8) {c d : Fin k}
    (same : primeKey c.val = primeKey d.val) : c = d := by
  have h := distinct_keys ⟨c.val,lt_of_lt_of_le c.isLt hk⟩
    ⟨d.val,lt_of_lt_of_le d.isLt hk⟩ same
  exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h)

theorem key_value {k : ℕ} (hk : k ≤ 8) (x : Fin k → ℝ) (c : Fin k) :
    eval (assign x) (indeterminate (primeKey c.val)) = x c := by
  rw [eval_variable,monomial_prime _ (key_prime hk c)]
  have hit : ∃ d : Fin k, primeKey d.val = primeKey c.val := ⟨c,rfl⟩
  simp only [assign,dif_pos hit]
  exact congrArg x (key_inj hk (Classical.choose_spec hit))


theorem System.realizationFrom {n : ℕ} {s : System} {prior : List Poly} [NeZero n] [NeZero s.palette] (hk : s.palette ≤ 8)
    (valid : s.checkedFrom n prior=true) (p : Fin n → Plane) (x : Fin s.palette → ℝ)
    (initial : Vanishes (assign x) prior)
    (inj : Function.Injective x) (nz : ∀ c, x c ≠ 0)
    (h : ∀ i j, i < j → sqDist (p i) (p j) = x (colour (k:=s.palette) s.word i j)) :
    ∀ e ∈ s.equations, eval (assign x) e.target = 0 := by
  let pt := fun i : ℕ => p (Fin.ofNat n i)
  apply System.consequencesFrom valid (assign x) pt initial
  · intro i j
    let a := Fin.ofNat n i
    let b := Fin.ofNat n j
    change eval (assign x) (if a.val=b.val then [] else
      indeterminate (primeKey (digit n s.word a.val b.val % s.palette))) = sqDist (p a) (p b)
    by_cases eq : a=b
    · rw [eq,if_pos rfl]
      simp [eval,sqDist]
    · rw [if_neg (fun e => eq (Fin.ext e))]
      change eval (assign x) (indeterminate (primeKey (colour (k:=s.palette) s.word a b).val)) = _
      rw [key_value hk x]
      rcases lt_or_gt_of_ne eq with lt | gt
      · exact (h a b lt).symm
      · have swap : colour (k:=s.palette) s.word a b = colour (k:=s.palette) s.word b a := by
          simp only [colour,digit,min_comm a.val b.val,max_comm a.val b.val]
        rw [swap,←h b a gt]
        exact congrArg (fun z : ℝ => z^2) (dist_comm (p b) (p a))
  · intro e he f hf
    have allRows := (Bool.and_eq_true_iff.mp valid).1
    have allFactors := List.all_eq_true.mp (show s.equations.all _ = true from allRows) e he
    obtain ⟨ha,hb⟩ := of_decide_eq_true (List.all_eq_true.mp allFactors f hf)
    let a : Fin s.palette := ⟨f.1,ha⟩
    by_cases zero : f.2 = 0
    · rw [factor,if_pos zero]
      exact (key_value hk x a).symm ▸ nz a
    · obtain ⟨hb,ne⟩ := hb.resolve_left zero
      let b : Fin s.palette := ⟨f.2-1,hb⟩
      rw [factor,if_neg zero,eval_sub,key_value hk x a,key_value hk x b]
      exact sub_ne_zero.mpr (fun eq => ne (congrArg Fin.val (inj eq)))


theorem System.realizationAt {n : ℕ} {s : System} [NeZero n] [NeZero s.palette]
    (hk : s.palette ≤ 8) (valid : s.checkedAt n=true) (p : Fin n → Plane)
    (x : Fin s.palette → ℝ) (inj : Function.Injective x) (nz : ∀ c, x c ≠ 0)
    (h : ∀ i j, i < j → sqDist (p i) (p j) = x (colour (k:=s.palette) s.word i j)) :
    ∀ e ∈ s.equations, eval (assign x) e.target = 0 :=
  System.realizationFrom hk valid p x (by simp [Vanishes]) inj nz h

end Erdos132.ReflectedSpectrum
#print axioms Erdos132.ReflectedSpectrum.Equation.forced
#print axioms Erdos132.ReflectedSpectrum.chain_forces
#print axioms Erdos132.ReflectedSpectrum.System.consequencesFrom

#print axioms Erdos132.ReflectedSpectrum.System.realizationAt

#print axioms Erdos132.ReflectedSpectrum.System.realizationFrom
