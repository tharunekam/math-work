import Mathlib

namespace Erdos132.UnitGradeCover

variable {F : Type*} [Field F]

def norm (p q : F × F) : F := (p.1-q.1)*(p.2-q.2)

theorem neg_one_forbidden (h3 : (3:F)=0) : ¬ ((-1:F)=0 ∨ (-1:F)=1) := by
  rintro (h | h)
  · have hz : (1:F)=0 := by linear_combination -h
    exact one_ne_zero hz
  · have hz : (1:F)=0 := by linear_combination h3+h
    exact one_ne_zero hz

theorem unit_pair_support (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=0 ∨ x*y=1)
    (h1 : (x-1)*(y-1)=0 ∨ (x-1)*(y-1)=1) :
    (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x= -1 ∧ y= -1) ∨
    (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · rcases mul_eq_zero.mp h0 with hx | hy
    · have hy' : y=1 := by rw [hx] at h1; linear_combination -h1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy'⟩)))
    · have hx' : x=1 := by rw [hy] at h1; linear_combination -h1
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx',hy⟩)))
  · rcases mul_eq_zero.mp h0 with hx | hy
    · have hy' : y=0 := by rw [hx] at h1; linear_combination -h1
      exact Or.inl ⟨hx,hy'⟩
    · have hx' : x=0 := by rw [hy] at h1; linear_combination -h1
      exact Or.inl ⟨hx',hy⟩
  · rcases mul_eq_zero.mp h1 with hx | hy
    · have hx' : x=1 := sub_eq_zero.mp hx
      rw [hx'] at h0
      exact Or.inr (Or.inl ⟨hx', by simpa using h0⟩)
    · have hy' : y=1 := sub_eq_zero.mp hy
      rw [hy'] at h0
      exact Or.inr (Or.inl ⟨by simpa using h0,hy'⟩)
  · have hs : x+y=1 := by linear_combination h0-h1
    have hp : (x+1)*(x+1)=0 := by linear_combination x*hs-h0+x*h3
    have hx : x+1=0 := (mul_eq_zero.mp hp).elim id id
    exact Or.inr (Or.inr (Or.inl ⟨by linear_combination hx,
      by linear_combination hs-hx+h3⟩))

theorem corner_support (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=0 ∨ x*y=1)
    (h1 : (x-1)*(y-1)=0 ∨ (x-1)*(y-1)=1)
    (hc : x*(y-1)=0 ∨ x*(y-1)=1) :
    (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x=0 ∧ y=1) := by
  rcases unit_pair_support h3 x y h0 h1 with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exfalso
    rcases h with ⟨hx,hy⟩
    rw [hx,hy] at hc
    have he : (-1:F)*(-1-1) = -1 := by linear_combination h3
    rw [he] at hc
    exact neg_one_forbidden h3 hc
  · exact Or.inr (Or.inr h)
  · exfalso
    rcases h with ⟨hx,hy⟩
    rw [hx,hy] at hc
    have he : (1:F)*(0-1) = -1 := by ring
    rw [he] at hc
    exact neg_one_forbidden h3 hc

theorem corner_cover (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=0 ∨ x*y=1)
    (h1 : (x-1)*(y-1)=0 ∨ (x-1)*(y-1)=1)
    (hc : x*(y-1)=0 ∨ x*(y-1)=1) :
    x=0 ∨ y=1 := by
  rcases corner_support h3 x y h0 h1 hc with h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.2
  · exact Or.inl h.1

/-- Count original vertices with multiplicity using two overlapping index sets. -/
theorem overlapping_cover {ι : Type*} [Fintype ι] (A : ι → F × F)
    (h3 : (3:F)=0) (a b c : ι)
    (ha : A a=(0,0)) (hb : A b=(1,1)) (hc : A c=(0,1))
    (hpal : ∀ i j, norm (A i) (A j)=0 ∨ norm (A i) (A j)=1)
    (H : ℕ)
    (hbound : ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, norm (A i) (A j)=0) → s.card≤H) :
    Fintype.card ι + 1 ≤ 2*H := by
  classical
  let U : Finset ι := Finset.univ.filter (fun i => (A i).1=0)
  let V : Finset ι := Finset.univ.filter (fun i => (A i).2=1)
  have hcover : U ∪ V = Finset.univ := by
    ext i
    have h0 := hpal i a
    have h1 := hpal i b
    have h2 := hpal i c
    rw [ha] at h0
    rw [hb] at h1
    rw [hc] at h2
    have hh := corner_cover h3 (A i).1 (A i).2
      (by simpa [norm] using h0) (by simpa [norm] using h1)
      (by simpa [norm] using h2)
    simp [U,V,hh]
  have hinter : c ∈ U ∩ V := by simp [U,V,hc]
  have hu : U.card≤H := by
    apply hbound
    intro i hi j hj
    have hi' : (A i).1=0 := (Finset.mem_filter.mp hi).2
    have hj' : (A j).1=0 := (Finset.mem_filter.mp hj).2
    simp [norm,hi',hj']
  have hv : V.card≤H := by
    apply hbound
    intro i hi j hj
    have hi' : (A i).2=1 := (Finset.mem_filter.mp hi).2
    have hj' : (A j).2=1 := (Finset.mem_filter.mp hj).2
    simp [norm,hi',hj']
  have hpos : 0 < (U ∩ V).card := Finset.card_pos.mpr ⟨c,hinter⟩
  have hcount := Finset.card_union_add_card_inter U V
  rw [hcover,Finset.card_univ] at hcount
  omega

theorem weighted_budget (a b c H : ℕ) (hc : 0<c)
    (ha : a+c≤H) (hb : b+c≤H) : a+b+c+1≤2*H := by omega

theorem two_stage_nine (n H : ℕ) (hn : n+1≤2*H) (hH : H≤5) : n≤9 := by omega

theorem three_stage_seventeen (n H : ℕ) (hn : n+1≤2*H) (hH : H≤9) : n≤17 := by omega

theorem two_overlapping_stages (n H K : ℕ) (hn : n+1≤2*H)
    (hH : H+1≤2*K) (hK : K≤3) : n≤9 := by omega

end Erdos132.UnitGradeCover

#print axioms Erdos132.UnitGradeCover.neg_one_forbidden
#print axioms Erdos132.UnitGradeCover.unit_pair_support
#print axioms Erdos132.UnitGradeCover.corner_support
#print axioms Erdos132.UnitGradeCover.corner_cover
#print axioms Erdos132.UnitGradeCover.overlapping_cover
#print axioms Erdos132.UnitGradeCover.weighted_budget
#print axioms Erdos132.UnitGradeCover.two_stage_nine
#print axioms Erdos132.UnitGradeCover.three_stage_seventeen
#print axioms Erdos132.UnitGradeCover.two_overlapping_stages
