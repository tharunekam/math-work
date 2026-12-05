import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FleetHelpers.BlankPseudoforest
open Finset
variable {V : Type*}

def Blank (r : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ ¬ r a b ∧ ¬ r b a

def Fork4 (r : V → V → Prop) (a b c d : V) : Prop :=
  (r a b ∧ r a c) ∨ (r a b ∧ r a d) ∨ (r a c ∧ r a d) ∨
  (r b a ∧ r b c) ∨ (r b a ∧ r b d) ∨ (r b c ∧ r b d) ∨
  (r c a ∧ r c b) ∨ (r c a ∧ r c d) ∨ (r c b ∧ r c d) ∨
  (r d a ∧ r d b) ∨ (r d a ∧ r d c) ∨ (r d b ∧ r d c)

def Covered (r : V → V → Prop) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → Fork4 r a b c d

def Mark (r : V → V → Prop) (a b : V) : Prop :=
  Blank r a b ∧ ∀ x, Blank r a x → x ≠ b → r x b

theorem blank_symm {r : V → V → Prop} {a b : V} (h : Blank r a b) : Blank r b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem mark_unique {r : V → V → Prop} (asym : ∀ x y, r x y → ¬ r y x)
    {a b c : V} (hb : Mark r a b) (hc : Mark r a c) : b = c := by
  by_contra h
  exact asym b c (hc.2 b hb.1 h) (hb.2 c hc.1 h.symm)

theorem mark_of_arc {r : V → V → Prop} (asym : ∀ x y, r x y → ¬ r y x)
    (cover : Covered r) {a b c : V} (ab : Blank r a b) (bc : Blank r b c)
    (ac : r a c) : Mark r a b := by
  refine ⟨ab, ?_⟩
  intro x ax xb
  have ca := asym a c ac
  have neac : a ≠ c := by rintro rfl; exact ca ac
  have necx : c ≠ x := by rintro rfl; exact ax.2.1 ac
  have h := cover a b c x ab.1 neac ax.1 bc.1 xb.symm necx
  grind [Fork4, Blank]

def Unmarked (r : V → V → Prop) (a b : V) : Prop :=
  Blank r a b ∧ ¬ Mark r b a

theorem unmarked_pair {r : V → V → Prop} (asym : ∀ x y, r x y → ¬ r y x)
    (cover : Covered r) {a b c : V} (bmem : Unmarked r a b)
    (cmem : Unmarked r a c) (ne : b ≠ c) : Blank r b c :=
  ⟨ne, fun h => bmem.2 (mark_of_arc asym cover (blank_symm bmem.1) cmem.1 h),
    fun h => cmem.2 (mark_of_arc asym cover (blank_symm cmem.1) bmem.1 h)⟩

theorem triangle_no_mark {r : V → V → Prop} (asym : ∀ x y, r x y → ¬ r y x)
    (cover : Covered r) {a b c x : V} (ab : Blank r a b) (ac : Blank r a c)
    (bc : Blank r b c) (marked : Mark r a x) : False := by
  by_cases bx : b = x
  · subst x
    exact bc.2.2 (marked.2 c ac bc.1.symm)
  by_cases cx : c = x
  · subst x
    exact bc.2.1 (marked.2 b ab bc.1)
  have noxb := asym b x (marked.2 b ab bx)
  have noxc := asym c x (marked.2 c ac cx)
  have ax := marked.1
  have h := cover a b c x ab.1 ac.1 ax.1 bc.1 bx cx
  grind [Fork4, Blank]

noncomputable def support [Fintype V] (p : V → Prop) : Finset V := by
  classical
  exact univ.filter p

@[simp] theorem mem_support [Fintype V] {p : V → Prop} {x : V} :
    x ∈ support p ↔ p x := by classical simp [support]

theorem support_card [Fintype V] (p : V → Prop) [DecidablePred p] :
    (support p).card = ∑ x : V, if p x then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [support]

theorem local_cap [Fintype V] {r : V → V → Prop}
    (asym : ∀ x y, r x y → ¬ r y x) (cover : Covered r) (a : V) :
    (support (Mark r a)).card + (support (Unmarked r a)).card ≤ 2 := by
  classical
  have m : (support (Mark r a)).card ≤ 1 :=
    card_le_one.mpr fun _ hb _ hc => mark_unique asym (mem_support.mp hb) (mem_support.mp hc)
  by_cases h : (support (Unmarked r a)).card ≤ 1
  · omega
  have two := one_lt_card_iff.mp (show 1 < (support (Unmarked r a)).card by omega)
  obtain ⟨b, c, hb, hc, ne⟩ := two
  have bu := mem_support.mp hb
  have cu := mem_support.mp hc
  have bc := unmarked_pair asym cover bu cu ne
  have empty : support (Mark r a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact triangle_no_mark asym cover bu.1 cu.1 bc (mem_support.mp hx)
  have cap : (support (Unmarked r a)).card ≤ 2 := by
    by_contra bad
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ :=
      two_lt_card_iff.mp (show 2 < (support (Unmarked r a)).card by omega)
    have ux := mem_support.mp hx
    have uy := mem_support.mp hy
    have uz := mem_support.mp hz
    have bxy := unmarked_pair asym cover ux uy xy
    have bxz := unmarked_pair asym cover ux uz xz
    have byz := unmarked_pair asym cover uy uz yz
    have ax := ux.1
    have ay := uy.1
    have az := uz.1
    have q := cover a x y z ax.1 ay.1 az.1 xy xz yz
    grind [Fork4, Blank]
  simpa [empty] using cap

theorem blank_degree_sum [Fintype V] {r : V → V → Prop}
    (asym : ∀ x y, r x y → ¬ r y x) (cover : Covered r) :
    (∑ a, (support (Blank r a)).card) ≤ 2 * Fintype.card V := by
  classical
  have row (a : V) : (support (Blank r a)).card =
      (support (fun b => Mark r b a)).card + (support (Unmarked r a)).card := by
    simp only [support_card, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    by_cases m : Mark r b a
    · have h := blank_symm m.1
      simp [Unmarked, m, h]
    · simp [Unmarked, m]
  have flip : (∑ a, (support (fun b => Mark r b a)).card) =
      ∑ a, (support (Mark r a)).card := by
    simp only [support_card]
    exact sum_comm
  calc
    _ = ∑ a, ((support (Mark r a)).card + (support (Unmarked r a)).card) := by
      simp only [row, sum_add_distrib, flip]
    _ ≤ ∑ _a : V, 2 := sum_le_sum fun a _ => local_cap asym cover a
    _ = _ := by simp [Nat.mul_comm]

end FleetHelpers.BlankPseudoforest

#print axioms FleetHelpers.BlankPseudoforest.mark_of_arc
#print axioms FleetHelpers.BlankPseudoforest.unmarked_pair
#print axioms FleetHelpers.BlankPseudoforest.triangle_no_mark
#print axioms FleetHelpers.BlankPseudoforest.local_cap
#print axioms FleetHelpers.BlankPseudoforest.blank_degree_sum
