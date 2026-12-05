import SinkOutmap

/-! Geometric uniqueness of the sink on every coordinate face implies the
outmap separation property. The proof changes prescribed zero outputs to ones
one coordinate at a time. -/

open Finset
open scoped Classical BigOperators

namespace MathFleet.W58.SinkOutmap

variable {ι : Type*} [DecidableEq ι]

/-- On S prescribe exactly the output bits in T. Outside S freeze the input to b. -/
def Fits (F : Cube ι → Cube ι) (S T : Finset ι) (b x : Cube ι) : Prop :=
  (∀ j ∈ S, F x j = decide (j ∈ T)) ∧ (∀ j ∉ S, x j = b j)

def UniqueSinkFaces (F : Cube ι → Cube ι) : Prop :=
  ∀ (S : Finset ι) (b : Cube ι), ∃! x, Fits F S ∅ b x

private def rest (F : Cube ι → Cube ι) (S T : Finset ι) (b : Cube ι)
    (a : ι) (x : Cube ι) : Prop :=
  (∀ j ∈ S, j ≠ a → F x j = decide (j ∈ T)) ∧ (∀ j ∉ S, x j = b j)

private theorem split_input (F : Cube ι → Cube ι) (S T : Finset ι) (b x : Cube ι)
    {a : ι} (ha : a ∈ S) (bit : Bool) :
    Fits F (S.erase a) T (Function.update b a bit) x ↔ rest F S T b a x ∧ x a = bit := by
  constructor
  · rintro ⟨ho,hi⟩
    refine ⟨⟨fun j hS hj => ho j (mem_erase.mpr ⟨hj,hS⟩), ?_⟩, ?_⟩
    · intro j hj
      have jne : j ≠ a := fun e => hj (e.symm ▸ ha)
      have hnot : j ∉ S.erase a := fun hm => hj (mem_erase.mp hm).2
      simpa [Function.update_of_ne jne] using hi j hnot
    · simpa using hi a (by simp)
  · rintro ⟨⟨ho,hi⟩,hb⟩
    refine ⟨fun j hj => ho j (mem_erase.mp hj).2 (mem_erase.mp hj).1, ?_⟩
    intro j hj
    by_cases e : j = a
    · subst j
      simpa using hb
    · have hnot : j ∉ S := fun hS => hj (mem_erase.mpr ⟨e,hS⟩)
      simpa [Function.update_of_ne e] using hi j hnot

private theorem split_output (F : Cube ι → Cube ι) (S T : Finset ι) (b x : Cube ι)
    {a : ι} (ha : a ∈ S) :
    Fits F S T b x ↔ rest F S T b a x ∧ F x a = decide (a ∈ T) := by
  constructor
  · rintro ⟨ho,hi⟩
    exact ⟨⟨fun j hj _ => ho j hj,hi⟩,ho a ha⟩
  · rintro ⟨⟨ho,hi⟩,h⟩
    refine ⟨?_,hi⟩
    intro j hj
    by_cases e : j = a
    · subst j
      exact h
    · exact ho j hj e

private theorem rest_insert (F : Cube ι → Cube ι) (S T : Finset ι) (b x : Cube ι)
    (a : ι) : rest F S (insert a T) b a x ↔ rest F S T b a x := by
  constructor <;> rintro ⟨ho,hi⟩ <;> refine ⟨?_,hi⟩ <;> intro j hj hja <;>
    simpa [hja] using ho j hj hja

private theorem transfer_unique {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x)
    (hp : ∃! x, P x) : ∃! x, Q x := by
  obtain ⟨x,hx,hu⟩ := hp
  exact ⟨x,(h x).mp hx,fun y hy => hu y ((h y).mpr hy)⟩

private theorem complementary_unique {α : Type*} (R : α → Prop) (a b : α → Bool)
    (h0 : ∃! x, R x ∧ a x = false) (h1 : ∃! x, R x ∧ a x = true)
    (hb : ∃! x, R x ∧ b x = false) : ∃! x, R x ∧ b x = true := by
  obtain ⟨x₀,r₀,u₀⟩ := h0
  obtain ⟨x₁,r₁,u₁⟩ := h1
  obtain ⟨z,hz,uz⟩ := hb
  have neq : x₀ ≠ x₁ := by
    intro e
    have ha := congrArg a e
    rw [r₀.2,r₁.2] at ha
    contradiction
  have cover (x) (hr : R x) : x = x₀ ∨ x = x₁ := by
    cases he : a x with
    | false => exact Or.inl (u₀ x ⟨hr,he⟩)
    | true => exact Or.inr (u₁ x ⟨hr,he⟩)
  have other (p q : α) (hq : R q) (bp : b p = false) (pq : p ≠ q)
      (hc : ∀ x, R x → x = p ∨ x = q) (uu : ∀ x, R x → b x = false → x = p) :
      ∃! x, R x ∧ b x = true := by
    have bq : b q = true := by
      cases h : b q with
      | false => exact (pq (uu q hq h).symm).elim
      | true => rfl
    refine ⟨q,⟨hq,bq⟩,?_⟩
    intro x hx
    rcases hc x hx.1 with e | e
    · subst x
      have impossible := hx.2
      rw [bp] at impossible
      contradiction
    · exact e
  rcases cover z hz.1 with e | e
  · subst z
    exact other x₀ x₁ r₁.1 hz.2 neq cover (fun x hr h => uz x ⟨hr,h⟩)
  · subst z
    exact other x₁ x₀ r₀.1 hz.2 neq.symm (fun x hr => (cover x hr).symm)
      (fun x hr h => uz x ⟨hr,h⟩)

/-- Every output pattern has exactly one preimage in each face. -/
theorem unique_all_patterns {F : Cube ι → Cube ι} (h : UniqueSinkFaces F) (T : Finset ι) :
    ∀ (S : Finset ι), T ⊆ S → ∀ b : Cube ι, ∃! x, Fits F S T b x := by
  induction T using Finset.induction_on with
  | empty =>
    intro S _ b
    exact h S b
  | @insert a T ha ih =>
    intro S hTS b
    have has : a ∈ S := hTS (mem_insert_self a T)
    have sub : T ⊆ S := fun _ hj => hTS (mem_insert_of_mem hj)
    have sub' : T ⊆ S.erase a := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => ha (e ▸ hj),sub hj⟩
    have inp (u : Bool) : ∃! x, rest F S T b a x ∧ x a = u :=
      transfer_unique (fun x => split_input F S T b x has u)
        (ih (S.erase a) sub' (Function.update b a u))
    have out : ∃! x, rest F S T b a x ∧ F x a = false :=
      transfer_unique (fun x => by simpa [ha] using split_output F S T b x has)
        (ih S sub b)
    have yes := complementary_unique (rest F S T b a) (fun x => x a) (fun x => F x a)
      (inp false) (inp true) out
    apply transfer_unique (hp := yes)
    intro x
    rw [split_output F S (insert a T) b x has, rest_insert]
    simp

variable [Fintype ι]

theorem separates_of_uniqueSinkFaces {F : Cube ι → Cube ι} (h : UniqueSinkFaces F) :
    Separates F := by
  intro x y hxy
  classical
  let S : Finset ι := univ.filter fun i => x i ≠ y i
  let T := S.filter fun i => F x i = true
  by_contra hn
  have same (i) (hi : i ∈ S) : F x i = F y i := by
    by_contra hf
    exact hn ⟨i,(mem_filter.mp hi).2,hf⟩
  have ox (i) (hi : i ∈ S) : F x i = decide (i ∈ T) := by
    cases e : F x i <;> simp [T,hi,e]
  have fx : Fits F S T x x := ⟨ox,fun _ _ => rfl⟩
  have fy : Fits F S T x y := by
    refine ⟨fun i hi => (same i hi).symm.trans (ox i hi),?_⟩
    intro i hi
    by_contra hd
    exact hi (mem_filter.mpr ⟨mem_univ _,Ne.symm hd⟩)
  obtain ⟨z,_,hz⟩ := unique_all_patterns h T S (fun _ hi => (mem_filter.mp hi).1) x
  exact hxy ((hz x fx).trans (hz y fy).symm)

theorem uso_central_moment_upper {F : Cube ι → Cube ι} (h : UniqueSinkFaces F) :
    (∑ x, centeredDegree F x) ≤ ∑ y : Cube ι, |signedWeight y| :=
  signed_upper (separates_of_uniqueSinkFaces h)

#print axioms unique_all_patterns
#print axioms separates_of_uniqueSinkFaces
#print axioms uso_central_moment_upper

end MathFleet.W58.SinkOutmap
