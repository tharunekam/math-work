import TopKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace MO121687.Full
open Finset MvPolynomial

theorem Below.refl {σ : Type*} (p : Poly σ) : Below p p := fun _ => le_rfl
theorem Below.trans {σ : Type*} {p q r : Poly σ} (h : Below p q) (g : Below q r) : Below p r :=
  fun m => (h m).trans (g m)

/-- Raising g-1 identical highest coordinates and their predecessor to their mean
preserves the sum of all inputs. -/
theorem merge_sum {σ : Type*} (a z : Poly σ) (h : ℕ) :
    a + h • (a+z) = (h+1) • (a+C ((h:ℚ)/(h+1))*z) := by
  have hc : C ((h:ℚ)+1)*C ((h:ℚ)/(h+1)) = (h:Poly σ) := by
    rw [← map_mul, show ((h:ℚ)+1)*((h:ℚ)/(h+1)) = h by field_simp, map_natCast]
  simp only [nsmul_eq_mul,Nat.cast_add_one,map_add,map_one,map_natCast] at hc ⊢
  calc
    _ = (↑h+1)*a+↑h*z := by ring
    _ = (↑h+1)*a+((↑h+1)*C ((h:ℚ)/(h+1)))*z := by rw [hc]
    _ = _ := by ring

/-- Strictly lower inputs are the prefix; the former top level is a+z.
The local inequality can be checked once with arbitrary positive
polynomials, then iterated without rebuilding a cumulative substitution. -/
def MergeCondition {σ : Type*} (n : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → 0<h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

private theorem collapse {σ : Type*} {n : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hh : 0<h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    ∃ u, (pre++List.replicate h top).sum = (List.replicate n u).sum ∧
      Below (F (pre++List.replicate h top)) (F (List.replicate n u)) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil =>
    have e : h = n := by simpa using hn
    subst h
    exact ⟨top,by simp,by simpa using (Below.refl (F (List.replicate n top)))⟩
  | append_singleton pre a ih =>
    have pn : pre.length+(h+1) = n := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hu : Positive u := ha.add hz'
    have hau : Below a u := by
      rw [below_iff]
      simpa [u] using hz'
    have hstep := step pre a z h pn hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    obtain ⟨v,hv,hvle⟩ := ih u (h+1) pn (by omega) hu ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    refine ⟨v,?_,?_⟩
    · have hsum := merge_sum a z h
      rw [hadd] at hsum
      change a+h • top=(h+1) • u at hsum
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate] at hv ⊢
      rw [add_assoc,hsum]
      exact hv
    · simpa [List.append_assoc] using hstep.trans hvle

/-- Global averaging on any nonempty sorted positive list. -/
theorem global_average {σ : Type*} {n r : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (diag : ∀ u, F (List.replicate n u) = u^r)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hn : 0<n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    have hc := collapse step pre a 1 hlen' (by decide) (hp a (by simp))
      (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
      (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))
    obtain ⟨v,hv,hvle⟩ := hc
    simp only [List.replicate_one] at hv hvle
    rw [diag] at hvle
    have he : C (1/(n:ℚ))*(pre++[a]).sum = v := by
      have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      rw [hv,List.sum_replicate,nsmul_eq_mul,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
      simp [hnq]
    rwa [he]

#print axioms merge_sum
#print axioms global_average
end MO121687.Full
