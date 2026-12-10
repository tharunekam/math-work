import ClassifierForceSizes

/-! # Extracting the matching between the two exterior classes.
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset

theorem single_partner (S : Finset V) (f : V → ℤ)
    (bin : ∀ i, f i = 0 ∨ f i = 1) (count : ∑ i ∈ S, f i = 1) :
    ∃! x : {i // i ∈ S}, f x = 1 := by
  have e : (S.filter fun i => f i = 1).card = 1 := by
    have z : ∑ i ∈ S, (if f i = 1 then (1:ℤ) else 0) = 1 := by
      apply Eq.trans _ count
      apply sum_congr rfl
      intro i _
      rcases bin i with h|h <;> simp [h]
    rw [sum_boole] at z
    exact_mod_cast z
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have f1 : x ∈ S.filter (fun i => f i = 1) := by rw [hx]; simp
  obtain ⟨xs,fx⟩ := mem_filter.mp f1
  refine ⟨⟨x,xs⟩,fx,?_⟩
  intro y hy
  have f2 : (y:V) ∈ S.filter (fun i => f i = 1) := mem_filter.mpr ⟨y.property,hy⟩
  rw [hx,mem_singleton] at f2
  exact Subtype.ext f2

theorem matching {B D E : Mat} (h : Frame B D E) {A L : Finset V}
    (row : ∀ i ∉ A, ∑ j ∈ L, B i j = 1)
    (col : ∀ j ∈ L, ∑ i ∈ Aᶜ, B i j = 1) :
    ∃ e : {i // i ∉ A} ≃ {j // j ∈ L}, ∀ i j : {i // i ∉ A},
      B i (e j) = if i = j then 1 else 0 := by
  have r (i : {i // i ∉ A}) := single_partner L (fun j => B i j) (h.binary i) (row i i.property)
  have c (j : {j // j ∈ L}) : ∃! i : {i // i ∉ A}, B i j = 1 := by
    obtain ⟨k,hk,huniq⟩ := single_partner Aᶜ (fun i => B i j) (fun i => h.binary i j)
      (col j j.property)
    refine ⟨⟨k,mem_compl.mp k.property⟩, hk, ?_⟩
    intro y hy
    have e := huniq ⟨y,mem_compl.mpr y.property⟩ hy
    have z := congrArg (fun u : {x // x ∈ Aᶜ} => (u : V)) e
    exact Subtype.ext z
  choose f hf using fun i => (r i).exists
  choose g hg using fun j => (c j).exists
  let e : {i // i ∉ A} ≃ {j // j ∈ L} :=
    ⟨f,g,fun i => (c (f i)).unique (hg _) (hf i),fun j => (r (g j)).unique (hf _) (hg j)⟩
  refine ⟨e,?_⟩
  intro i j
  split
  · subst j
    exact hf i
  · rename_i ne
    exact (h.binary i (e j)).resolve_right fun hij => ne ((c (e j)).unique hij (hf j))

lemma count_hit (B : Mat) (A : Finset V) (j : V) :
    hit B A j = ∑ i ∈ A, B i j := by
  simp [hit, Matrix.mulVec, dotProduct, ind, mul_ite]

lemma no_entry {B D E : Mat} (h : Frame B D E) {A : Finset V}
    {i j : V} (hi : i ∈ A) (z : hit B A j = 0) : B i j = 0 := by
  rw [count_hit] at z
  have nn (x : V) (_ : x ∈ A) : 0 ≤ B x j := by rcases h.binary x j with e|e <;> omega
  exact (sum_eq_zero_iff_of_nonneg nn).mp z i hi

theorem matching_counts {B D E : Mat} (h : Frame B D E) {A : Finset V}
    (h1 : size (hit B A) 1 = 0) (h3 : size (hit B A) 3 = 0)
    (ext2 : ∀ i ∉ A, (adj B *ᵥ ind A) i = 2) :
    (∀ j ∉ level (hit B A) 2, hit B A j = 0) ∧
    (∀ i ∉ A, ∑ j ∈ level (hit B A) 2, B i j = 1) ∧
    (∀ j ∈ level (hit B A) 2, ∑ i ∈ Aᶜ, B i j = 1) := by
  have avoid (k : ℤ) (z : size (hit B A) k = 0) (j : V) : hit B A j ≠ k := by
    intro e
    have ne : (level (hit B A) k).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have pos := card_pos.mpr ne
    unfold size at z
    omega
  have zero (j : V) (hj : j ∉ level (hit B A) 2) : hit B A j = 0 := by
    have f := avoid 1 h1 j
    have g := avoid 3 h3 j
    obtain ⟨lo,hi⟩ := hit_bounds h A j
    simp [level] at hj
    omega
  refine ⟨zero,?_,?_⟩
  · intro i hi
    have e := ext2 i hi
    rw [(exterior h hi).1] at e
    have eq : (∑ j, B i j * hit B A j) = 2 * ∑ j ∈ level (hit B A) 2, B i j := by
      rw [level, sum_filter, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hz : hit B A j = 2
      · rw [if_pos hz, hz, mul_comm]
      · have z := zero j (by simp [level,hz])
        rw [if_neg hz, z, mul_zero, mul_zero]
    omega
  · intro j hj
    have e : hit B A j = 2 := (mem_filter.mp hj).2
    rw [count_hit] at e
    have k := sum_add_sum_compl A (fun i => B i j)
    rw [e,h.cols] at k
    omega

end Cage70.Fiber
#print axioms Cage70.Fiber.matching
#print axioms Cage70.Fiber.matching_counts
