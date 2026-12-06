import RegularRingCoordinates
import RingCrossCount

namespace Erdos132.RingDirectionWeights

open Finset
open Erdos132.RingCrossCount (Pair angle)
open Erdos132.RegularRingCoordinates (rootValue)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

def liftRoot {n m : ℕ} (divides : m ∣ n) (y : rootsOfUnity m ℂ) : rootsOfUnity n ℂ :=
  ⟨y.val,(rootsOfUnity_le_of_dvd divides) y.property⟩

def offset {n m : ℕ} (divides : m ∣ n) (q : Pair n m) : rootsOfUnity n ℂ :=
  q.1 / liftRoot divides q.2

/-- The second endpoint and the oriented quotient independently determine
the original ordered pair. -/
def split {n m : ℕ} (divides : m ∣ n) : Pair n m ≃ rootsOfUnity n ℂ × rootsOfUnity m ℂ where
  toFun q := (offset divides q,q.2)
  invFun q := (q.1*liftRoot divides q.2,q.2)
  left_inv q := by rcases q with ⟨x,y⟩; simp [offset]
  right_inv q := by rcases q with ⟨x,y⟩; simp [offset]

theorem offset_val {n m : ℕ} (divides : m ∣ n) (q : Pair n m) :
    ((offset divides q : rootsOfUnity n ℂ) : ℂˣ) = angle q := rfl

/-- Every chosen set of angular quotients has m times as many ordered
physical index pairs, before any reflection or coincidence of distances. -/
theorem weighted {n m : ℕ} [NeZero n] [NeZero m] (divides : m ∣ n)
    (test : rootsOfUnity n ℂ → Prop) :
    ((univ : Finset (Pair n m)).filter (fun q => test (offset divides q))).card =
      ((univ : Finset (rootsOfUnity n ℂ)).filter test).card*m := by
  classical
  let E := split divides
  let T := ((univ : Finset (rootsOfUnity n ℂ)).filter test) ×ˢ (univ : Finset (rootsOfUnity m ℂ))
  have e : ((univ : Finset (Pair n m)).filter (fun q => test (offset divides q))).card = T.card := by
    apply card_bij (fun q _ => E q)
    · intro q h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,mem_univ _⟩
    · intro p _ q _ eq
      exact E.injective eq
    · intro q h
      refine ⟨E.symm q,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply q⟩
      change test (E (E.symm q)).1
      rw [E.apply_symm_apply]
      exact (mem_filter.mp (mem_product.mp h).1).2
  have mc : (univ : Finset (rootsOfUnity m ℂ)).card = m := by
    rw [card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  simpa only [T,card_product,mc] using e

theorem oriented_fiber {n m : ℕ} [NeZero n] [NeZero m] (divides : m ∣ n) (u : rootsOfUnity n ℂ) :
    ((univ : Finset (Pair n m)).filter (fun q => offset divides q = u)).card = m := by
  classical
  let E := split divides
  have e : ((univ : Finset (Pair n m)).filter (fun q => offset divides q = u)).card =
      (univ : Finset (rootsOfUnity m ℂ)).card := by
    apply card_bij (fun q _ => q.2)
    · intro q _
      exact mem_univ _
    · intro a ha b hb y
      apply E.injective
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) y
    · intro y _
      let q := E.symm (u,y)
      have es : E q = (u,y) := E.apply_symm_apply _
      refine ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · exact congrArg Prod.fst es
      · exact congrArg Prod.snd es
  exact e.trans (by rw [card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity])

/-- Two injective finite enumerations of exactly the same directions have
the same counts for every test of a direction, including a squared chord equality. -/
theorem reindex {α β γ : Type*} [Fintype α] [Fintype β] (u : α → γ) (v : β → γ)
    (hu : Function.Injective u) (hv : Function.Injective v) (same : Set.range u = Set.range v)
    (test : γ → Prop) :
    ((univ : Finset α).filter (fun a => test (u a))).card =
    ((univ : Finset β).filter (fun b => test (v b))).card := by
  classical
  have each (a : α) : u a ∈ Set.range v := by rw [←same]; exact ⟨a,rfl⟩
  let f (a : α) := Classical.choose (each a)
  have agrees (a : α) : v (f a) = u a := Classical.choose_spec (each a)
  apply card_bij (fun a _ => f a)
  · intro a h
    exact mem_filter.mpr ⟨mem_univ _,by rw [agrees]; exact (mem_filter.mp h).2⟩
  · intro a _ b _ eq
    exact hu ((agrees a).symm.trans ((congrArg v eq).trans (agrees b)))
  · intro b h
    have ink : v b ∈ Set.range u := by rw [same]; exact ⟨b,rfl⟩
    obtain ⟨a,eq⟩ := ink
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp h).2⟩,
      hv ((agrees a).trans eq)⟩

/-- Reindex prescribed finite subsets using their membership criteria. This also
works when the two filters use different decidability witnesses for the same test. -/
theorem reindex_membership {α β γ : Type*} [Fintype α] [Fintype β]
    (u : α → γ) (v : β → γ) (hu : Function.Injective u) (hv : Function.Injective v)
    (same : Set.range u = Set.range v) (test : γ → Prop) {S : Finset α} {T : Finset β}
    (left : ∀ a, a ∈ S ↔ test (u a)) (right : ∀ b, b ∈ T ↔ test (v b)) :
    S.card=T.card := by
  classical
  let f (a : α) := Classical.choose (show u a ∈ Set.range v by rw [←same]; exact ⟨a,rfl⟩)
  have agrees (a : α) : v (f a)=u a := Classical.choose_spec
    (show u a ∈ Set.range v by rw [←same]; exact ⟨a,rfl⟩)
  apply card_bij (fun a _ => f a)
  · intro a ha
    apply (right (f a)).mpr
    rw [agrees]
    exact (left a).mp ha
  · intro a _ b _ eq
    exact hu ((agrees a).symm.trans ((congrArg v eq).trans (agrees b)))
  · intro b hb
    have member : v b ∈ Set.range u := by rw [same]; exact ⟨b,rfl⟩
    obtain ⟨a,eq⟩ := member
    refine ⟨a,(left a).mpr ?_,hv ((agrees a).trans eq)⟩
    rw [eq]
    exact (right b).mp hb

end Erdos132.RingDirectionWeights
#print axioms Erdos132.RingDirectionWeights.split
#print axioms Erdos132.RingDirectionWeights.offset_val
#print axioms Erdos132.RingDirectionWeights.weighted
#print axioms Erdos132.RingDirectionWeights.oriented_fiber
#print axioms Erdos132.RingDirectionWeights.reindex
