import FormalConjecturesUtil

/-! # Empirical lower-endpoint counts of integer Sidon differences

Count the labels through a fixed gap horizon whose lower marks lie below a
separate cutoff. The difference injectivity is the standard Sidon argument,
also used in ihateSAS's canonical finite dyadic count for Erdős 1191.
The two population comparisons apply to arbitrary, possibly infinite, rulers.
-/

namespace W96PeakEndpointCounts

open Finset
open scoped Classical

noncomputable section

def marks (A : Set ℕ) (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter (· ∈ A)

theorem mem_marks {A : Set ℕ} {X x : ℕ} :
    x∈marks A X ↔ x∈A ∧ x≤X := by
  simp [marks,Nat.lt_succ_iff,and_comm]

def pairs (A : Set ℕ) (X N : ℕ) : Finset (ℕ × ℕ) :=
  (marks A X ×ˢ marks A (N+X)).filter (fun p => p.1<p.2 ∧ p.2≤p.1+N)

def observed (A : Set ℕ) (X N : ℕ) : Finset ℕ :=
  (pairs A X N).image (fun p => p.2-p.1)

theorem mem_pairs {A : Set ℕ} {X N x y : ℕ} :
    (x,y)∈pairs A X N ↔ x∈A ∧ x≤X ∧ y∈A ∧ x<y ∧ y≤x+N := by
  simp only [pairs,mem_filter,mem_product,mem_marks]
  constructor
  · rintro ⟨⟨⟨hx,hX⟩,hy,_⟩,lt,le⟩
    exact ⟨hx,hX,hy,lt,le⟩
  · rintro ⟨hx,hX,hy,lt,le⟩
    exact ⟨⟨⟨hx,hX⟩,hy,by omega⟩,lt,le⟩

/-- Membership describes a positive represented gap through N, with a lower
mark at most X. It does not require Sidonicity. -/
theorem mem_observed {A : Set ℕ} {X N d : ℕ} :
    d∈observed A X N ↔ 0<d ∧ d≤N ∧ ∃ x∈A, x≤X ∧ x+d∈A := by
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,hp,eq⟩ := mem_image.mp hd
    obtain ⟨hx,hX,hy,lt,le⟩ := mem_pairs.mp hp
    change y-x=d at eq
    exact ⟨by omega,by omega,x,hx,hX,by rwa [show x+d=y by omega]⟩
  · rintro ⟨pos,le,x,hx,hX,hy⟩
    exact mem_image.mpr ⟨(x,x+d),mem_pairs.mpr ⟨hx,hX,hy,by omega,by omega⟩,by simp⟩

private theorem gap_inj {A : Set ℕ} (sid : IsSidon A) (X N : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.2-p.1) (pairs A X N : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq eq
  obtain ⟨hx,_,hy,xy,_⟩ := mem_pairs.mp hp
  obtain ⟨hu,_,hv,uv,_⟩ := mem_pairs.mp hq
  change y-x=v-u at eq
  rcases sid y hy v hv u hu x hx (by omega) with h | h
  · exact Prod.ext h.2.symm h.1
  · have bad := h.1
    omega

/-- Every observed label has exactly one represented pair in a Sidon ruler. -/
theorem card_observed {A : Set ℕ} (sid : IsSidon A) (X N : ℕ) :
    (observed A X N).card=(pairs A X N).card :=
  card_image_of_injOn (gap_inj sid X N)

theorem marks_mono (A : Set ℕ) : Monotone (marks A) := by
  intro X N h x hx
  obtain ⟨ha,le⟩ := mem_marks.mp hx
  exact mem_marks.mpr ⟨ha,le.trans h⟩

private theorem rectangle_subset (A : Set ℕ) (X N : ℕ) :
    marks A X ×ˢ (marks A N \ marks A X) ⊆ pairs A X N := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨full,out⟩ := mem_sdiff.mp hy
  obtain ⟨xa,xle⟩ := mem_marks.mp hx
  obtain ⟨ya,yle⟩ := mem_marks.mp full
  have high : X<y := by
    by_contra! h
    exact out (mem_marks.mpr ⟨ya,h⟩)
  exact mem_pairs.mpr ⟨xa,xle,ya,by omega,by omega⟩

/-- A lower population times the complementary upper population bounds the
empirical count from below. Enlarging the upper horizon gives an upper bound. -/
theorem population_sandwich {A : Set ℕ} (sid : IsSidon A) {X N : ℕ} (hXN : X≤N) :
    (marks A X).card*((marks A N).card-(marks A X).card) ≤ (observed A X N).card ∧
    (observed A X N).card ≤ (marks A X).card*(marks A (N+X)).card := by
  rw [card_observed sid]
  constructor
  · simpa only [card_product,card_sdiff_of_subset (marks_mono A hXN)] using
      card_le_card (rectangle_subset A X N)
  · simpa only [card_product] using
      (card_le_card (filter_subset _ (marks A X ×ˢ marks A (N+X))) :
        (pairs A X N).card ≤ (marks A X ×ˢ marks A (N+X)).card)

/-- On a perfect difference sequence this finite observation equals its direct
filter on the first N given lower endpoints. Only their representations
through N are assumed. -/
theorem lower_endpoints {A : Set ℕ} (sid : IsSidon A) (b : ℕ → ℕ) (X N : ℕ)
    (repr : ∀ d∈Icc 1 N, b d∈A ∧ b d+d∈A) :
    observed A X N=(Icc 1 N).filter (fun d => b d≤X) := by
  ext d
  rw [mem_observed,mem_filter,mem_Icc]
  constructor
  · rintro ⟨pos,le,x,hx,hX,hy⟩
    have hd : d∈Icc 1 N := mem_Icc.mpr ⟨pos,le⟩
    obtain ⟨hb,ht⟩ := repr d hd
    rcases sid (x+d) hy (b d+d) ht (b d) hb x hx (by omega) with h | h
    · exact ⟨⟨pos,le⟩,by have := h.2; omega⟩
    · have bad := h.1
      omega
  · rintro ⟨⟨pos,le⟩,lo⟩
    obtain ⟨hb,ht⟩ := repr d (mem_Icc.mpr ⟨pos,le⟩)
    exact ⟨pos,le,b d,hb,lo,ht⟩

/-- The number of positive integer q for which q²(x+1) is at most N. -/
def weight (N x : ℕ) : ℕ := Nat.sqrt (N/(x+1))

/-- A finite weighted sum over oriented pairs, available for imperfect rulers. -/
def weighted (A : Set ℕ) (N : ℕ) : ℕ :=
  ∑ p ∈ pairs A N N, weight N p.1

private theorem rectangle_sum (U V : Finset ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ U ×ˢ V, f p.1)=V.card*(∑ x ∈ U, f x) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,mul_sum]

theorem weighted_sandwich {A : Set ℕ} {X N : ℕ} (hXN : X≤N) :
    ((marks A N).card-(marks A X).card)*(∑ x ∈ marks A X, weight N x) ≤ weighted A N ∧
    weighted A N ≤ (marks A (N+N)).card*(∑ x ∈ marks A N, weight N x) := by
  have incl : pairs A X N ⊆ pairs A N N := by
    rintro ⟨x,y⟩ hp
    obtain ⟨ha,lo,hb,lt,hi⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨ha,lo.trans hXN,hb,lt,hi⟩
  constructor
  · have lo := sum_le_sum_of_subset_of_nonneg ((rectangle_subset A X N).trans incl)
      (f:= fun p : ℕ × ℕ => weight N p.1) (by intros; positivity)
    simpa only [rectangle_sum,card_sdiff_of_subset (marks_mono A hXN),weighted] using lo
  · have up := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun p : ℕ × ℕ => p.1<p.2 ∧ p.2≤p.1+N)
        (marks A N ×ˢ marks A (N+N)))
      (f:= fun p : ℕ × ℕ => weight N p.1) (by intros; positivity)
    simpa only [rectangle_sum] using up

theorem weighted_mono (A : Set ℕ) : Monotone (weighted A) := by
  intro M N le
  have inc : pairs A M M ⊆ pairs A N N := by
    rintro ⟨x,y⟩ hp
    obtain ⟨ha,lo,hb,lt,hi⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨ha,lo.trans le,hb,lt,by omega⟩
  exact (sum_le_sum (s:=pairs A M M) (fun p _ =>
      show weight M p.1≤weight N p.1 from
        Nat.sqrt_le_sqrt (Nat.div_le_div_right le))).trans
    (sum_le_sum_of_subset_of_nonneg inc (by intros; positivity))

/-- On a perfect ruler the pair statistic is exactly one sum of the first N
given lower endpoints. A large lower endpoint contributes zero. -/
theorem weighted_endpoints {A : Set ℕ} (sid : IsSidon A) (b : ℕ → ℕ) (N : ℕ)
    (repr : ∀ d∈Icc 1 N, b d∈A ∧ b d+d∈A) :
    weighted A N = ∑ d ∈ Icc 1 N, weight N (b d) := by
  have label (p : ℕ × ℕ) (hp : p∈pairs A N N) : b (p.2-p.1)=p.1 := by
    rcases p with ⟨x,y⟩
    obtain ⟨hx,_,hy,lt,le⟩ := mem_pairs.mp hp
    have hd : y-x∈Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨hb,ht⟩ := repr _ hd
    rcases sid y hy (b (y-x)+(y-x)) ht (b (y-x)) hb x hx (by omega) with h | h
    · exact h.2
    · have bad := h.1
      omega
  calc
    weighted A N = ∑ p ∈ pairs A N N, weight N (b (p.2-p.1)) := by
      exact sum_congr rfl (fun p hp => by rw [label p hp])
    _ = ∑ d ∈ observed A N N, weight N (b d) :=
      (sum_image (gap_inj sid N N)).symm
    _ = ∑ d ∈ Icc 1 N, weight N (b d) := by
      rw [lower_endpoints sid b N N repr,sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : b d≤N
      · simp [h]
      · simp [h,weight,Nat.div_eq_of_lt (show N<b d+1 by omega)]

end

end W96PeakEndpointCounts
