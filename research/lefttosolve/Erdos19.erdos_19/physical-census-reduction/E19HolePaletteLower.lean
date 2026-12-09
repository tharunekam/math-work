import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace E19HolePaletteLower
abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

theorem at_hole (L : Family) (hole : Point) {n : ℕ}
    (covers : ∀ x : Point, x ≠ hole → ∃ A ∈ L, hole ∈ A ∧ x ∈ A)
    (small : ∀ A ∈ L, hole ∈ A → A.card ≤ 2)
    (color : L → Fin n)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B) :
    12 ≤ n := by
  classical
  let others := (Finset.univ : Finset Point).erase hole
  have select (x : others) : ∃ A : L, hole ∈ A.val ∧ x.val ∈ A.val := by
    obtain ⟨A,mem,inH,inX⟩ := covers x.val (Finset.mem_erase.mp x.property).1
    exact ⟨⟨A,mem⟩,inH,inX⟩
  let line (x : others) : L := Classical.choose (select x)
  have onLine (x : others) : hole ∈ (line x).val ∧ x.val ∈ (line x).val :=
    Classical.choose_spec (select x)
  have separate : Function.Injective line := by
    intro x y equal
    by_contra diff
    have xy : x.val ≠ y.val := fun h => diff (Subtype.ext h)
    have xh : x.val ≠ hole := (Finset.mem_erase.mp x.property).1
    have yh : y.val ≠ hole := (Finset.mem_erase.mp y.property).1
    have yOn : y.val ∈ (line x).val := by rw [equal]; exact (onLine y).2
    let three : Finset Point := {hole,x.val,y.val}
    have subset : three ⊆ (line x).val := by
      intro p hp
      simp only [three,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with h | h | h
      · rw [h]; exact (onLine x).1
      · rw [h]; exact (onLine x).2
      · rw [h]; exact yOn
    have card : three.card = 3 := by simp [three,xy,xh.symm,yh.symm]
    have le := Finset.card_le_card subset
    have cap := small _ (line x).property (onLine x).1
    omega
  have injection : Function.Injective (fun x : others => color (line x)) := by
    intro x y eq
    by_contra distinct
    have diff : line x ≠ line y := fun h => distinct (separate h)
    exact proper (line x) (line y) diff ⟨hole,Finset.mem_inter.mpr ⟨(onLine x).1,(onLine y).1⟩⟩ eq
  have count := Fintype.card_le_of_injective _ injection
  simpa [others,Finset.card_erase_of_mem] using count

theorem from_support (L : Family) {n : ℕ}
    (covers : ∀ x y : Point, x ≠ y → ∃ A ∈ L, x ∈ A ∧ y ∈ A)
    (support : ((L.filter fun A => 3 ≤ A.card).biUnion id).card ≤ 12)
    (color : L → Fin n)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B) :
    12 ≤ n := by
  classical
  let used := (L.filter fun A => 3 ≤ A.card).biUnion id
  have absent : ∃ h : Point, h ∉ used := by
    by_contra! every
    have all : used = Finset.univ := Finset.ext fun x => by simp [every x]
    change used.card ≤ 12 at support
    rw [all] at support
    norm_num [Point] at support
  obtain ⟨hole,missing⟩ := absent
  apply at_hole L hole (fun x hx => covers hole x (Ne.symm hx)) _ color proper
  intro A member here
  by_contra! large
  exact missing (Finset.mem_biUnion.mpr ⟨A,Finset.mem_filter.mpr ⟨member,by omega⟩,here⟩)

end E19HolePaletteLower
#print axioms E19HolePaletteLower.at_hole
#print axioms E19HolePaletteLower.from_support
