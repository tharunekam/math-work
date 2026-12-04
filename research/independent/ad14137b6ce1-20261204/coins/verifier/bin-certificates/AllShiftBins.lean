import FiniteBinOccupancy
import CoinDifferenceBound

open Finset
open scoped BigOperators
namespace IndependentCoins489584.Bins

/-- All integer starts of a d-site bin containing the integer coordinate x. -/
noncomputable def startsOf (d : ℕ) (x : ℤ) : Finset ℤ := Icc (x-d+1) x

/-- The finite union relevant when only centers in C contribute. -/
noncomputable def binStarts (C : Finset ℤ) (d : ℕ) : Finset ℤ := C.biUnion (startsOf d)

noncomputable def binAt (C : Finset ℤ) (d : ℕ) (a : ℤ) : Finset ℤ :=
  C.filter (fun x => a ∈ startsOf d x)

lemma mem_startsOf (d : ℕ) (x a : ℤ) :
    a ∈ startsOf d x ↔ a ≤ x ∧ x < a+d := by simp only [startsOf,mem_Icc]; omega

lemma startsOf_card (d : ℕ) (x : ℤ) : (startsOf d x).card=d := by
  rw [startsOf,Int.card_Icc]
  omega

lemma start_fiber_single (C : Finset ℤ) (d : ℕ) {x : ℤ} (hc : x∈C) :
    (binStarts C d).filter (fun a => a∈startsOf d x) = startsOf d x := by
  ext a
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hc,h⟩,h⟩

/-- Averaging over all disjoint-grid shifts counts each center exactly d times. -/
theorem all_starts_weight (C : Finset ℤ) (d : ℕ) (w : ℤ → ℕ) :
    (∑ a ∈ binStarts C d, ∑ x ∈ binAt C d a, w x) = d*(∑ x ∈ C, w x) := by
  simp only [binAt, sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter,start_fiber_single C d hx]
  simp [startsOf_card,nsmul_eq_mul]

private noncomputable def zEnds (P : Finset ℤ) : ℤ × ℤ := by
  classical
  exact if h : ∃ v : ℤ × ℤ, v.1 < v.2 ∧ P = {v.1,v.2} then h.choose else (0,0)

private theorem zEnds_spec (P : Finset ℤ) (card : P.card=2) :
    (zEnds P).1 < (zEnds P).2 ∧ P = {(zEnds P).1,(zEnds P).2} := by
  obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp card
  have h : ∃ v : ℤ × ℤ, v.1<v.2 ∧ P={v.1,v.2} := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨(x,y),h,e⟩
    · exact ⟨(y,x),h,e.trans (Finset.pair_comm x y)⟩
  simpa [zEnds,h] using h.choose_spec

noncomputable def pairGap (P : Finset ℤ) : ℕ :=
  ((zEnds P).2-(zEnds P).1).toNat

lemma pairGap_ordered {x y : ℤ} (lt : x<y) : pairGap {x,y}=(y-x).toNat := by
  let P : Finset ℤ := {x,y}
  have hp : P.card=2 := by simp [P,lt.ne]
  obtain ⟨ord,eq⟩ := zEnds_spec P hp
  have l : (zEnds P).1∈P := eq.ge (mem_insert_self _ _)
  have r : (zEnds P).2∈P := eq.ge (mem_insert_of_mem (mem_singleton_self _))
  change (zEnds P).1∈({x,y} : Finset ℤ) at l
  change (zEnds P).2∈({x,y} : Finset ℤ) at r
  simp only [mem_insert,mem_singleton] at l r
  have left : (zEnds P).1=x := by omega
  have right : (zEnds P).2=y := by omega
  change ((zEnds P).2-(zEnds P).1).toNat=_
  rw [left,right]

private lemma start_fiber_pair (C : Finset ℤ) (d : ℕ) (P : Finset ℤ)
    (hp : P ∈ C.powersetCard 2) :
    (binStarts C d).filter (fun a => P ⊆ binAt C d a) =
      Icc ((zEnds P).2-d+1) ((zEnds P).1) := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hp
  obtain ⟨lt,eq⟩ := zEnds_spec P card
  have left : (zEnds P).1∈P := eq.ge (mem_insert_self _ _)
  have right : (zEnds P).2∈P := eq.ge (mem_insert_of_mem (mem_singleton_self _))
  ext a
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨_, inside⟩
    have x := (mem_filter.mp (inside left)).2
    have y := (mem_filter.mp (inside right)).2
    rw [mem_startsOf] at x y
    omega
  · rintro ⟨lo,hi⟩
    have x : a∈startsOf d (zEnds P).1 := (mem_startsOf ..).2 (by omega)
    have y : a∈startsOf d (zEnds P).2 := (mem_startsOf ..).2 (by omega)
    refine ⟨mem_biUnion.mpr ⟨_,sub left,x⟩,?_⟩
    intro z hz
    have disj := eq.le hz
    rcases mem_insert.mp disj with h|h
    · subst z; exact mem_filter.mpr ⟨sub hz,x⟩
    · have e := mem_singleton.mp h
      subst z; exact mem_filter.mpr ⟨sub hz,y⟩

private lemma start_fiber_pair_card (C : Finset ℤ) (d : ℕ) (P : Finset ℤ)
    (hp : P ∈ C.powersetCard 2) :
    ((binStarts C d).filter (fun a => P ⊆ binAt C d a)).card = d-pairGap P := by
  rw [start_fiber_pair C d P hp,Int.card_Icc,pairGap]
  have lt := (zEnds_spec P (mem_powersetCard.mp hp).2).1
  omega

private lemma pair_bin_filter (C : Finset ℤ) (d : ℕ) (a : ℤ) :
    (binAt C d a).powersetCard 2 =
      (C.powersetCard 2).filter (fun P => P ⊆ binAt C d a) := by
  ext P
  simp only [mem_powersetCard,mem_filter]
  have sub : binAt C d a ⊆ C := filter_subset _ _
  exact ⟨fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

/-- The precise all-shift contribution of an unordered pair is d minus
    its gap, truncated at zero. -/
theorem all_starts_pair_identity (C : Finset ℤ) (d : ℕ) :
    (∑ a ∈ binStarts C d, (binAt C d a).card.choose 2) =
      ∑ P ∈ C.powersetCard 2, (d-pairGap P) := by
  calc
    _ = ∑ a ∈ binStarts C d, ∑ P ∈ C.powersetCard 2,
        (if P ⊆ binAt C d a then 1 else 0) := by
      apply sum_congr rfl
      intro a _
      rw [←card_powersetCard,pair_bin_filter,card_eq_sum_ones,sum_filter]
    _ = ∑ P ∈ C.powersetCard 2, ∑ a ∈ binStarts C d,
        (if P ⊆ binAt C d a then 1 else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      rw [←sum_filter]
      simpa using start_fiber_pair_card C d P hP

/-- A gap-dependent price is charged once for each start containing both
    contributors. This applies to arbitrary nonnegative integer gap prices. -/
theorem all_starts_weighted_pair_identity (C : Finset ℤ) (d : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ binStarts C d, ∑ P ∈ (binAt C d a).powersetCard 2, f (pairGap P)) =
      ∑ P ∈ C.powersetCard 2, (d-pairGap P)*f (pairGap P) := by
  calc
    _ = ∑ a ∈ binStarts C d, ∑ P ∈ C.powersetCard 2,
        (if P ⊆ binAt C d a then f (pairGap P) else 0) := by
      apply sum_congr rfl
      intro a _
      rw [pair_bin_filter,sum_filter]
    _ = ∑ P ∈ C.powersetCard 2, ∑ a ∈ binStarts C d,
        (if P ⊆ binAt C d a then f (pairGap P) else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      rw [←sum_filter]
      simp [start_fiber_pair_card C d P hP,nsmul_eq_mul]

/-- The weighted gap budget controlling the sum of all-shift intrabin pairs. -/
theorem all_starts_gap_price_budget (C : Finset ℤ) (d : ℕ) (E : Finset ℕ) (f : ℕ → ℕ)
    (perm : ∀ x ∈ C, ∀ y ∈ C, x<y → (y-x).toNat<d → (y-x).toNat∈E)
    (d2 : ∀ g : ℕ, 0<g → ∀ F : Finset ℤ, (∀ x ∈ F, x∈C ∧ x+(g:ℤ)∈C) → F.card ≤ 2) :
    (∑ a ∈ binStarts C d, ∑ P ∈ (binAt C d a).powersetCard 2, f (pairGap P)) ≤
      2*(∑ g ∈ E, (d-g)*f g) := by
  classical
  let live := (C.powersetCard 2).filter (fun P => pairGap P<d)
  have info {P : Finset ℤ} (hp : P∈live) :
      (zEnds P).1 < (zEnds P).2 ∧ P={(zEnds P).1,(zEnds P).2} ∧
      (zEnds P).1∈C ∧ (zEnds P).2∈C ∧ pairGap P<d := by
    obtain ⟨hP,lt⟩ := mem_filter.mp hp
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hP
    obtain ⟨xy,e⟩ := zEnds_spec P card
    exact ⟨xy,e,sub (e.ge (mem_insert_self _ _)),
      sub (e.ge (mem_insert_of_mem (mem_singleton_self _))),lt⟩
  have maps (P : Finset ℤ) (hp : P∈live) : pairGap P∈E := by
    obtain ⟨xy,_,hx,hy,lt⟩ := info hp
    exact perm _ hx _ hy xy lt
  have fiber (g : ℕ) (_hg : g∈E) : (live.filter (fun P => pairGap P=g)).card ≤ 2 := by
    let U := live.filter (fun P => pairGap P=g)
    let x (P : Finset ℤ) := (zEnds P).1
    have point {P : Finset ℤ} (hp : P∈U) :
        x P∈C ∧ x P+(g:ℤ)∈C ∧ P={x P,x P+(g:ℤ)} ∧ 0<g := by
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      obtain ⟨lt,e,hx,hy,_⟩ := info hp
      change ((zEnds P).2-(zEnds P).1).toNat=g at eq
      have yy : (zEnds P).2=(zEnds P).1+(g:ℤ) := by omega
      exact ⟨hx,yy ▸ hy,by simpa only [x,yy] using e,by omega⟩
    by_cases h : U=∅
    · change U.card ≤ 2
      simp [h]
    · obtain ⟨P,hP⟩ := nonempty_iff_ne_empty.mpr h
      have inj : Set.InjOn x (U : Set (Finset ℤ)) := by
        intro A hA B hB eq
        calc
          A = {x A,x A+(g:ℤ)} := (point hA).2.2.1
          _ = {x B,x B+(g:ℤ)} := by rw [eq]
          _ = B := (point hB).2.2.1.symm
      change U.card ≤ 2
      rw [←card_image_of_injOn inj]
      apply d2 g (point hP).2.2.2
      intro z hz
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
      exact ⟨(point hT).1,(point hT).2.1⟩
  rw [all_starts_weighted_pair_identity]
  have restrict : (∑ P ∈ C.powersetCard 2, (d-pairGap P)*f (pairGap P)) =
      ∑ P ∈ live, (d-pairGap P)*f (pairGap P) := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro P hp absent
    have no : ¬pairGap P<d := fun h => absent (mem_filter.mpr ⟨hp,h⟩)
    rw [Nat.sub_eq_zero_of_le (by omega : d≤pairGap P),zero_mul]
  rw [restrict, ←sum_fiberwise_of_maps_to' maps (fun g => (d-g)*f g), mul_sum]
  apply sum_le_sum
  intro g hg
  simpa using Nat.mul_le_mul_right ((d-g)*f g) (fiber g hg)

theorem all_starts_pair_budget (C : Finset ℤ) (d : ℕ) (E : Finset ℕ)
    (perm : ∀ x ∈ C, ∀ y ∈ C, x<y → (y-x).toNat<d → (y-x).toNat∈E)
    (d2 : ∀ g : ℕ, 0<g → ∀ F : Finset ℤ, (∀ x ∈ F, x∈C ∧ x+(g:ℤ)∈C) → F.card ≤ 2) :
    (∑ a ∈ binStarts C d, (binAt C d a).card.choose 2) ≤ 2*(∑ g ∈ E, (d-g)) := by
  simpa [card_powersetCard] using all_starts_gap_price_budget C d E (fun _ => 1) perm d2

/-- Any certified per-bin price envelope can also use nonconstant gap prices. -/
theorem all_starts_variable_price (C : Finset ℤ) (d scale : ℕ) (E : Finset ℕ)
    (f : ℕ → ℕ) (w env : ℤ → ℕ)
    (perm : ∀ x ∈ C, ∀ y ∈ C, x<y → (y-x).toNat<d → (y-x).toNat∈E)
    (d2 : ∀ g : ℕ, 0<g → ∀ F : Finset ℤ, (∀ x ∈ F, x∈C ∧ x+(g:ℤ)∈C) → F.card ≤ 2)
    (cap : ∀ a ∈ binStarts C d, scale*(∑ x ∈ binAt C d a, w x) ≤
      env a+∑ P ∈ (binAt C d a).powersetCard 2, f (pairGap P)) :
    scale*(d*(∑ x ∈ C, w x)) ≤ (∑ a ∈ binStarts C d, env a)+2*(∑ g ∈ E,(d-g)*f g) := by
  rw [←all_starts_weight,mul_sum]
  exact (sum_le_sum cap).trans (by
    rw [sum_add_distrib]
    exact Nat.add_le_add_left (all_starts_gap_price_budget C d E f perm d2) _)

/-- Averaged price certificate before rounding: scale times d times covered
    mass fits the center-pair charge and the sum of individual bin envelopes. -/
theorem all_starts_price (C : Finset ℤ) (d scale price : ℕ) (E : Finset ℕ)
    (w : ℤ → ℕ) (b : ℤ → ℕ) (hp : 0<price)
    (perm : ∀ x ∈ C, ∀ y ∈ C, x<y → (y-x).toNat<d → (y-x).toNat∈E)
    (d2 : ∀ g : ℕ, 0<g → ∀ F : Finset ℤ, (∀ x ∈ F, x∈C ∧ x+(g:ℤ)∈C) → F.card ≤ 2)
    (cap : ∀ a ∈ binStarts C d, ∀ x ∈ binAt C d a, w x ≤ b a) :
    scale*(d*(∑ x ∈ C, w x)) ≤
      price*(2*(∑ g ∈ E, (d-g))) + ∑ a ∈ binStarts C d, priceEnvelope (scale*b a) price := by
  have h : d*(∑ x ∈ C,w x) ≤ ∑ a ∈ binStarts C d, (binAt C d a).card*b a := by
    rw [←all_starts_weight]
    apply sum_le_sum
    intro a ha
    calc
      _ ≤ ∑ _x ∈ binAt C d a, b a := sum_le_sum (fun x hx => cap a ha x hx)
      _ = _ := by simp
  exact (Nat.mul_le_mul_left scale h).trans (quadratic_price_bound (binStarts C d) b
    (fun a => (binAt C d a).card) scale price _ hp (all_starts_pair_budget C d E perm d2))

/-- Transfer the positive-difference fiber bound to signed, translated
    coordinates. The actual lower coin may come from either member of the
    normalized pair, so the gap-dependent lower map permits both orientations. -/
theorem normalized_diff_two {S : Set ℕ} (pos : ∀ x∈S, 0<x)
    (gaps : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c)
    (uni : OMA.S_mo_489584.UniqueSSR S) (C : Finset ℤ) (Q : ℕ) (posQ : 0<Q)
    (anchor : ℕ → ℤ → ℕ)
    (maps : ∀ g : ℕ, 0<g → ∀ x∈C, x+(g:ℤ)∈C →
      anchor g x∈S ∧ anchor g x+Q*g∈S)
    (inj : ∀ g : ℕ, 0<g → ∀ x∈C, x+(g:ℤ)∈C → ∀ y∈C, y+(g:ℤ)∈C →
      anchor g x=anchor g y → x=y) :
    ∀ g : ℕ, 0<g → ∀ F : Finset ℤ, (∀ x∈F, x∈C ∧ x+(g:ℤ)∈C) → F.card ≤ 2 := by
  intro g hg F hf
  have good : Set.InjOn (anchor g) (F : Set ℤ) := by
    intro x hx y hy eq
    exact inj g hg x (hf x hx).1 (hf x hx).2 y (hf y hy).1 (hf y hy).2 eq
  rw [←card_image_of_injOn good]
  apply IndependentCoins489584.RankTwo.difference_card_le_two pos gaps uni (Nat.mul_pos posQ hg)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact maps g hg x (hf x hx).1 (hf x hx).2

end IndependentCoins489584.Bins
#print axioms IndependentCoins489584.Bins.all_starts_weight
#print axioms IndependentCoins489584.Bins.all_starts_pair_identity
#print axioms IndependentCoins489584.Bins.all_starts_pair_budget
#print axioms IndependentCoins489584.Bins.all_starts_price

#print axioms IndependentCoins489584.Bins.normalized_diff_two
#print axioms IndependentCoins489584.Bins.all_starts_gap_price_budget
#print axioms IndependentCoins489584.Bins.all_starts_variable_price
