import TwinsCrossMatrix
import ClassifierStripTags

/-! # Order the two children of each parent by the opposing parent
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def orient (M : Mat) (s : Bool) : Mat := if s then fun i j => M j i else M

theorem orient_flip (M : Mat) (s : Bool) (i j : I) :
    orient M (!s) i j = orient M s j i := by cases s <;> rfl

def later (f : I → Bool) (i : I) := decide (∃ j, j < i ∧ f j = true)
def child (i : I) (v : Bool) : Fin 12 :=
  ⟨2*i.val + if v then 1 else 0,by split <;> omega⟩
def upper (u : Fin 12) : Bool := decide (u.val % 2 = 1)
def wing (M : Mat) (s : Bool) (i j : I) : Fin 12 := child i (later (orient M s i) j)

theorem slot_child (i : I) (v : Bool) : slot (child i v) = i := by revert i v; decide
theorem upper_child (i : I) (v : Bool) : upper (child i v) = v := by revert i v; decide
theorem child_slot (u : Fin 12) : child (slot u) (upper u) = u := by revert u; decide

lemma later_lt {f : I → Bool} (d : degree f ≤ 2) {i j : I} (a : f i = true)
    (b : f j = true) (lt : i < j) : later f i ≠ later f j := by
  have late : later f j = true := decide_eq_true ⟨i,lt,a⟩
  intro eq
  obtain ⟨k,ki,c⟩ := of_decide_eq_true (eq.trans late)
  have sub : ({k,i,j} : Finset I) ⊆ univ.filter (fun t => f t = true) := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have sz : ({k,i,j} : Finset I).card = 3 := by
    rw [card_insert_of_notMem (by simp [ki.ne,(ki.trans lt).ne]),
        card_insert_of_notMem (by simp [lt.ne]),card_singleton]
  have bad := (card_le_card sub).trans d
  omega

theorem later_eq {f : I → Bool} (d : degree f ≤ 2) {i j : I}
    (a : f i = true) (b : f j = true) : later f i = later f j ↔ i = j := by
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact iff_of_false (later_lt d a b lt) lt.ne
  · simp
  · exact iff_of_false (later_lt d b a lt).symm lt.ne.symm

def liftKids (p : Equiv.Perm I) (r : I → Equiv.Perm Bool) : Equiv.Perm (Fin 12) where
  toFun u := child (p (slot u)) (r (slot u) (upper u))
  invFun v := child (p.symm (slot v)) ((r (p.symm (slot v))).symm (upper v))
  left_inv u := by simp only [slot_child,upper_child,Equiv.symm_apply_apply,child_slot]
  right_inv v := by simp only [slot_child,upper_child,Equiv.apply_symm_apply,child_slot]

variable {b : Bool} {R : Inc} {M : Mat}
abbrev Orders := Bool → Equiv.Perm I

def Ranked (b : Bool) (R : Inc) (M : Mat) (p : Orders) :=
  ∀ s i j, orient M s i j = cross b R s (p s i) (p (!s) j)

theorem Ranked.bound {p : Orders} (rank : Ranked b R M p)
    (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    degree (orient M s i) ≤ 2 := by
  let S := univ.filter (fun j => orient M s i j = true)
  have sub : S.map (p (!s)).toEmbedding ⊆
      univ.filter (fun j => cross b R s (p s i) j = true) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(rank s i j).symm.trans (mem_filter.mp hj).2⟩
  have le := (card_le_card sub).trans (cross_degree h t s (p s i))
  rw [card_map] at le
  exact le

theorem Ranked.order {p : Orders} (rank : Ranked b R M p)
    (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    ∃ r : Equiv.Perm Bool, (b = true → p s i = 0 → r false = false) ∧
    ∀ j u v, Meet b R s u v → slot u = p s i → slot v = p (!s) j →
      r (later (orient M s i) j) = upper u := by
  let S := univ.filter (fun j => orient M s i j = true)
  have real (j : I) (hj : j ∈ S) :
      ∃ u v, Meet b R s u v ∧ slot u = p s i ∧ slot v = p (!s) j :=
    cross_iff.mp ((rank s i j).symm.trans (mem_filter.mp hj).2)
  by_cases block : b = true ∧ p s i = 0
  · refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
    intro j u v e hu _
    exact ((show ∀ c k, active c k → c = true → slot k ≠ 0 by decide) b u e.1
      block.1 (hu.trans block.2)).elim
  choose! f g fg using real
  have inj (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) :
      upper (f x) = upper (f y) ↔ x = y := by
    constructor
    · intro eq
      obtain ⟨u,a,c⟩ := fg x hx
      obtain ⟨v,d,e⟩ := fg y hy
      have key : f x = f y := by
        rw [← child_slot (f x),← child_slot (f y),a,d,eq]
      rw [← key] at v
      exact (p (!s)).injective (c.symm.trans ((congrArg slot (u.right_unique h t v)).trans e))
    · rintro rfl
      rfl
  obtain ⟨r,spec⟩ := Strip.extend_partial (later (orient M s i)) (fun j => upper (f j)) S
    (fun x hx y hy => (later_eq (rank.bound h t s i) (mem_filter.mp hx).2
      (mem_filter.mp hy).2).trans (inj x hx y hy).symm)
  refine ⟨r,fun a d => (block ⟨a,d⟩).elim,?_⟩
  intro j u v e hu hv
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,(rank s i j).trans
    (cross_iff.mpr ⟨u,v,e,hu,hv⟩)⟩
  obtain ⟨m,hf,hg⟩ := fg j hj
  have eq := same_slot h t m e (hf.trans hu.symm)
    (congrArg (fun z : I => z.val / 2) (hg.trans hv.symm))
  exact (spec j hj).trans (congrArg upper eq.1)

end Cage70.Twins
#print axioms Cage70.Twins.later_eq
#print axioms Cage70.Twins.Ranked.bound
#print axioms Cage70.Twins.Ranked.order
