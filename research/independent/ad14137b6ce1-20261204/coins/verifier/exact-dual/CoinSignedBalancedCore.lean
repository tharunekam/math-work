import CoinSignedCarryCosts
import CoinSignedNeutralWalk
namespace CoinSignedDual

/-- A strict upper set of each prescribed size exists, allowing ties in the weight. -/
theorem upper_set_card {α : Type*} [DecidableEq α] (s : Finset α) (weight : α → ℤ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ s, weight i < weight j → j ∈ t := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,hcard,hup⟩ := ih (by omega)
    have hne : (s \ t).Nonempty := by
      by_contra hn
      have he : s \ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hs : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp he
      have := Finset.card_le_card hs
      omega
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image (s \ t) weight hne
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert x t, Finset.insert_subset hxs ht, ?_, ?_⟩
    · simp [Finset.card_insert_of_notMem hxt, hcard]
    · intro i hit j hjs hlt
      rcases Finset.mem_insert.mp hit with rfl | hit
      · by_contra hj
        have hjt : j ∉ t := fun h => hj (Finset.mem_insert_of_mem h)
        have := hmax j (Finset.mem_sdiff.mpr ⟨hjs,hjt⟩)
        omega
      · exact Finset.mem_insert_of_mem (hup i hit j hjs hlt)

def orientationWeight (b : ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if b i then (1:ℤ) else -1

theorem feasible_block_count (b : ℕ → Bool) (t k : ℕ) (hk : k ≤ t) :
    ∃ s : Finset ℕ, s ⊆ Finset.range t ∧ s.card = k ∧
      ∀ i, i+1 < t → Step (b i) (decide (i ∈ s)) (decide (i+1 ∈ s)) := by
  obtain ⟨s,hs,hcard,hup⟩ := upper_set_card (Finset.range t) (orientationWeight b) k
    (by simpa using hk)
  refine ⟨s,hs,hcard,?_⟩
  intro i hi
  have hwi : orientationWeight b (i+1) = orientationWeight b i + (if b i then (1:ℤ) else -1) := by
    simp [orientationWeight, Finset.sum_range_succ]
  have hir : i ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have his : i+1 ∈ Finset.range t := Finset.mem_range.mpr hi
  cases hb : b i
  · simp [hb] at hwi
    by_cases h : i+1 ∈ s
    · have hh := hup (i+1) h i hir (by omega)
      simp [Step, bitInt, h, hh]
    · simp [Step, bitInt, h]
      split <;> omega
  · simp [hb] at hwi
    by_cases h : i ∈ s
    · have hh := hup i h (i+1) his (by omega)
      simp [Step, bitInt, h, hh]
    · simp [Step, bitInt, h]
      split <;> omega

end CoinSignedDual

#print axioms CoinSignedDual.upper_set_card
#print axioms CoinSignedDual.feasible_block_count

namespace CoinSignedDual

def Chain (n : ℕ) (b p : ℕ → Bool) : Prop :=
  ∀ i, i+1 < n → Step (b i) (p i) (p (i+1))

def gain (b p : ℕ → Bool) (a d : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if p i then (if b i then a else a-d) else 0

def initialSegment (j : ℕ) (i : ℕ) : Bool := decide (i < j)
def finalSegment (j : ℕ) (i : ℕ) : Bool := decide (j ≤ i)

theorem step_same (b c : Bool) : Step b c c := by
  cases b <;> simp [Step]

theorem chain_initial {n j : ℕ} {b : ℕ → Bool} (h : b j = false) :
    Chain n b (initialSegment (j+1)) := by
  intro i hi
  by_cases he : i=j
  · subst i
    simp [Step,bitInt,initialSegment,h]
  · have heq : initialSegment (j+1) i = initialSegment (j+1) (i+1) := by
      by_cases ht : i < j+1
      · have ht' : i+1 < j+1 := by omega
        simp [initialSegment,ht,ht']
      · have ht' : ¬i+1 < j+1 := by omega
        simp [initialSegment,ht,ht']
    rw [heq]
    exact step_same _ _

theorem chain_final {n j : ℕ} {b : ℕ → Bool} (h : b j = true) :
    Chain n b (finalSegment (j+1)) := by
  intro i hi
  by_cases he : i=j
  · subst i
    simp [Step,bitInt,finalSegment,h]
  · have heq : finalSegment (j+1) i = finalSegment (j+1) (i+1) := by
      by_cases ht : j+1 ≤ i
      · have ht' : j+1 ≤ i+1 := by omega
        simp [finalSegment,ht,ht']
      · have ht' : ¬j+1 ≤ i+1 := by omega
        simp [finalSegment,ht,ht']
    rw [heq]
    exact step_same _ _

theorem gain_initial {n j : ℕ} (hj : j ≤ n) (b : ℕ → Bool) (a d : ℤ) :
    gain b (initialSegment j) a d n = walk b a d j := by
  classical
  have hf : (Finset.range n).filter (fun i => i < j) = Finset.range j := by
    ext i
    simp
    omega
  simp only [gain, initialSegment, decide_eq_true_eq, walk]
  rw [←Finset.sum_filter, hf]

theorem gain_split (n j : ℕ) (b : ℕ → Bool) (a d : ℤ) :
    gain b (initialSegment j) a d n + gain b (finalSegment j) a d n = walk b a d n := by
  simp only [gain, walk, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i<j
  · simp [initialSegment,finalSegment,h,Nat.not_le.mpr h]
  · simp [initialSegment,finalSegment,h,Nat.le_of_not_gt h]

theorem neutral_cut_signs {n : ℕ} {b : ℕ → Bool} {a d : ℤ}
    (hbest : ∀ p, Chain n b p → gain b p a d n ≤ 0)
    (hend : walk b a d n = 0) : CutSigns b a d n := by
  intro j hj
  have hpre := gain_initial (n := n) (j := j+1) (by omega) b a d
  cases he : b j with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hpre ▸ hbest _ (chain_initial he)
  | true =>
    simp only [↓reduceIte]
    have hl := hbest _ (chain_final he)
    have hsplit := gain_split n (j+1) b a d
    omega

end CoinSignedDual

#print axioms CoinSignedDual.gain_initial
#print axioms CoinSignedDual.gain_split
#print axioms CoinSignedDual.neutral_cut_signs

namespace CoinSignedDual

/-- Integer gap of adjacent optimal values and the distance since its last reset. -/
def GapAge (a d gap cross : ℤ) : Prop :=
  a-d ≤ gap ∧ gap ≤ a ∧ ∃ age : ℤ, 0 ≤ age ∧ age < d ∧
    d ∣ gap-(1-age)*a ∧ 1-age ≤ cross

theorem zero_of_dvd_in_open_band {d z : ℤ} (hz : d ∣ z) (hl : -d < z) (hr : z < d) :
    z=0 := by
  by_cases h : 0 ≤ z
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h hr hz
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ -z) (by omega : -z < d)
      (dvd_neg.mpr hz)
    omega

theorem gap_reset {a d gap cross : ℤ} (ha : 0 < a) (had : a < d)
    (hgap : gap = a ∨ gap = a-d) (hcross : 1 ≤ cross) : GapAge a d gap cross := by
  rcases hgap with rfl | rfl
  · refine ⟨by omega,le_rfl,0,le_rfl,by omega,?_,by omega⟩
    simp
  · refine ⟨le_rfl,by omega,0,le_rfl,by omega,?_,by omega⟩
    refine ⟨-1,?_⟩
    ring

theorem gap_nonreset {a d g z g' z' : ℤ} (ha : 0 < a) (had : a < d)
    (ht : g ≠ 2*a-d) (h : GapAge a d g z)
    (hlo : a-d ≤ g') (hhi : g' ≤ a) (hmod : d ∣ g'-(g-a)) (hz : z-1 ≤ z') :
    GapAge a d g' z' := by
  obtain ⟨hgl,hgr,k,hk0,hkd,hkg,hkz⟩ := h
  have hlt : k+1<d := by
    by_contra hn
    have hlast : k=d-1 := by omega
    have hdv : d ∣ g-(2*a-d) := by
      have he : g-(2*a-d) = (g-(1-k)*a)+d*(1-a) := by rw [hlast]; ring
      rw [he]
      exact dvd_add hkg (dvd_mul_right d _)
    have hz0 := zero_of_dvd_in_open_band hdv (by omega) (by omega)
    omega
  refine ⟨hlo,hhi,k+1,by omega,hlt,?_,by omega⟩
  have he : g'-(1-(k+1))*a = (g'-(g-a))+(g-(1-k)*a) := by ring
  rw [he]
  exact dvd_add hmod hkg

theorem gap_cross_floor {a d gap cross : ℤ} (h : GapAge a d gap cross) :
    2-d ≤ cross := by
  obtain ⟨_,_,k,_,hk,_,hc⟩ := h
  omega

end CoinSignedDual

#print axioms CoinSignedDual.gap_reset
#print axioms CoinSignedDual.gap_nonreset
#print axioms CoinSignedDual.gap_cross_floor

namespace CoinSignedDual.Price

abbrev Offers := ℤ → ℤ → Prop

def Band (d l h s : ℤ) : Prop := l ≤ s ∧ s ≤ h ∧ d ∣ s-l

theorem band_union {d l₁ h₁ l₂ h₂ s : ℤ}
    (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) (hgap : l₂ ≤ h₁+d)
    (hc : d ∣ l₂-l₁) (hend : d ∣ h₁-l₁) :
    (Band d l₁ h₁ s ∨ Band d l₂ h₂ s) ↔ Band d l₁ h₂ s := by
  constructor
  · rintro (⟨h₀,h₁',hz⟩ | ⟨h₀,h₁',hz⟩)
    · exact ⟨h₀,le_trans h₁' hh,hz⟩
    · refine ⟨le_trans hl h₀,h₁',?_⟩
      rw [show s-l₁=(s-l₂)+(l₂-l₁) by ring]
      exact dvd_add hz hc
  · rintro ⟨h₀,h₂',hz⟩
    by_cases hx : s ≤ h₁
    · exact Or.inl ⟨h₀,hx,hz⟩
    · have hv : d ∣ s - h₁ := by
        rw [show s-h₁=(s-l₁)-(h₁-l₁) by ring]
        exact dvd_sub hz hend
      have hx' := Int.le_of_dvd (by omega : 0 < s-h₁) hv
      refine Or.inr ⟨by omega,h₂',?_⟩
      rw [show s-l₂=(s-l₁)-(l₂-l₁) by ring]
      exact dvd_sub hz hc

def move (R : Offers) (c t : ℤ) : Offers := fun v s => R (v-c) (s-t)
def either (R S : Offers) : Offers := fun v s => R v s ∨ S v s
def singleton (c t : ℤ) : Offers := fun v s => v=c ∧ s=t

structure Profile (R : Offers) (d : ℤ) where
  val : ℤ
  low : ℤ
  high : ℤ
  bounds : low ≤ high
  congr : d ∣ high-low
  least : ∀ {v s}, R v s → val ≤ v
  slopes : ∀ s, R val s ↔ Band d low high s

def sing (c t d : ℤ) : Profile (singleton c t) d where
  val:=c
  low:=t
  high:=t
  bounds:=le_rfl
  congr:=by simp
  least:=fun h => le_of_eq h.1.symm
  slopes:=by intro s; simp [singleton,Band]; constructor <;> intro h
             · subst s; simp
             · omega

namespace Profile

variable {R S : Offers} {d : ℤ}

def shifted (q : Profile R d) (c t : ℤ) : Profile (move R c t) d where
  val:=q.val+c
  low:=q.low+t
  high:=q.high+t
  bounds:=by linarith [q.bounds]
  congr:=by simpa using q.congr
  least:=by intro v s h; have := q.least h; omega
  slopes:=by
    intro s
    change R ((q.val+c)-c) (s-t) ↔ _
    rw [add_sub_cancel_right,q.slopes]
    simp only [Band]
    obtain ⟨h₁,h₂⟩ : (q.low ≤ s-t ↔ q.low+t ≤ s) ∧ (s-t ≤ q.high ↔ s ≤ q.high+t) := by omega
    rw [h₁,h₂]
    have hx : s-t-q.low = s-(q.low+t) := by ring
    rw [hx]

def leftOfLt (p : Profile R d) (q : Profile S d) (h : p.val<q.val) :
    Profile (either R S) d where
  val:=p.val
  low:=p.low
  high:=p.high
  bounds:=p.bounds
  congr:=p.congr
  least:=by rintro v s (hr|hs); exact p.least hr; exact le_trans (le_of_lt h) (q.least hs)
  slopes:=by
    intro s
    constructor
    · rintro (hr|hs)
      · exact (p.slopes s).mp hr
      · have := q.least hs
        omega
    · exact fun hx => Or.inl ((p.slopes s).mpr hx)

def rightOfLt (p : Profile R d) (q : Profile S d) (h : q.val<p.val) :
    Profile (either R S) d where
  val:=q.val
  low:=q.low
  high:=q.high
  bounds:=q.bounds
  congr:=q.congr
  least:=by rintro v s (hr|hs); exact le_trans (le_of_lt h) (p.least hr); exact q.least hs
  slopes:=by
    intro s
    constructor
    · rintro (hr|hs)
      · have := p.least hr
        omega
      · exact (q.slopes s).mp hs
    · exact fun hx => Or.inr ((q.slopes s).mpr hx)

def tied (p : Profile R d) (q : Profile S d) (hv : p.val=q.val)
    (hl : q.low≤p.low) (hh : q.high≤p.high) (hgap : p.low≤q.high+d)
    (hc : d∣p.low-q.low) : Profile (either R S) d where
  val:=p.val
  low:=q.low
  high:=p.high
  bounds:=le_trans q.bounds hh
  congr:=by
    rw [show p.high-q.low=(p.high-p.low)+(p.low-q.low) by ring]
    exact dvd_add p.congr hc
  least:=by rintro v s (hr|hs); exact p.least hr; exact hv ▸ q.least hs
  slopes:=by
    intro s
    change (R p.val s ∨ S p.val s) ↔ _
    rw [p.slopes,hv,q.slopes,or_comm]
    exact band_union hl hh hgap hc q.congr

theorem low_mem (p : Profile R d) : R p.val p.low :=
  (p.slopes _).mpr ⟨le_rfl,p.bounds,by simp⟩

theorem high_mem (p : Profile R d) : R p.val p.high :=
  (p.slopes _).mpr ⟨p.bounds,le_rfl,p.congr⟩

end Profile
end CoinSignedDual.Price

#print axioms CoinSignedDual.Price.band_union
#print axioms CoinSignedDual.Price.Profile.tied

namespace CoinSignedDual

def pPrefix (k : ℕ) (b c : ℕ → Bool) : ℤ :=
  ∑ i ∈ Finset.range k, posDigit (b i) (c i) (c (i+1))
def nPrefix (k : ℕ) (b c : ℕ → Bool) : ℤ :=
  ∑ i ∈ Finset.range k, negDigit (b i) (c i) (c (i+1))

def adjustP (u v : Bool) : ℤ := if u && !v then 1 else 0
def adjustN (u v : Bool) : ℤ := if v && !u then 1 else 0

theorem adjust_signed (u v : Bool) : adjustP u v - adjustN u v = bitInt u - bitInt v := by
  cases u <;> cases v <;> norm_num [adjustP,adjustN,bitInt]

def spliceP (n j : ℕ) (b u v : ℕ → Bool) : ℤ :=
  pPrefix j b u + (posCost n b v - pPrefix j b v) + adjustP (u j) (v j)
def spliceN (n j : ℕ) (b u v : ℕ → Bool) : ℤ :=
  nPrefix j b u + (negCost n b v - nPrefix j b v) + adjustN (u j) (v j)

theorem splice_step {n j : ℕ} {b u v : ℕ → Bool} (hu : Valid n b u) (hv : Valid n b v)
    (hj : j<n) :
    (spliceP n (j+1) b u v - spliceN n (j+1) b u v) -
    (spliceP n j b u v - spliceN n j b u v) = bitInt (v (j+1))-bitInt (u (j+1)) := by
  have h₁ := (step_costs (hu j hj)).2.2
  have h₂ := (step_costs (hv j hj)).2.2
  have h₃ := adjust_signed (u j) (v j)
  have h₄ := adjust_signed (u (j+1)) (v (j+1))
  simp only [digit] at h₁ h₂
  simp only [spliceP,spliceN,pPrefix,nPrefix,Finset.sum_range_succ]
  omega

theorem splice_first (n : ℕ) (b u v : ℕ → Bool) (h : u 0=v 0) :
    spliceP n 0 b u v - spliceN n 0 b u v = posCost n b v - negCost n b v := by
  have := adjust_signed (u 0) (v 0)
  simp only [spliceP,spliceN,pPrefix,nPrefix, Finset.range_zero,Finset.sum_empty]
  rw [h] at *
  omega

theorem splice_last (n : ℕ) (b u v : ℕ → Bool) :
    spliceP n n b u v - spliceN n n b u v = posCost n b u - negCost n b u := by
  have := adjust_signed (u n) (v n)
  simp only [spliceP,spliceN,posCost,negCost,pPrefix,nPrefix]
  omega

theorem int_sequence_hits_zero (f : ℕ → ℤ) (n : ℕ) (h₀ : f 0 ≤ 0) (hn : 0 ≤ f n)
    (hs : ∀ j<n, f (j+1) ≤ f j + 1) : ∃ j ≤ n, f j=0 := by
  induction n with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ n ih =>
    by_cases h : 0 ≤ f n
    · obtain ⟨j,hj,hj'⟩ := ih h (fun k hk => hs k (by omega))
      exact ⟨j,by omega,hj'⟩
    · have hlast := hs n (by omega)
      exact ⟨n+1,le_rfl,by omega⟩

theorem balanced_splice {n : ℕ} {b u v : ℕ → Bool} (hu : Valid n b u) (hv : Valid n b v)
    (h₀ : u 0=v 0) (hpos : negCost n b u ≤ posCost n b u)
    (hneg : posCost n b v ≤ negCost n b v) :
    ∃ j ≤ n, spliceP n j b u v = spliceN n j b u v := by
  let f := fun j => spliceP n j b u v - spliceN n j b u v
  have hstart : f 0 ≤ 0 := by dsimp [f]; rw [splice_first n b u v h₀]; omega
  have hend : 0 ≤ f n := by dsimp [f]; rw [splice_last]; omega
  obtain ⟨j,hj,he⟩ := int_sequence_hits_zero f n hstart hend (by
    intro j hj
    have h:=splice_step hu hv hj
    change spliceP n (j+1) b u v-spliceN n (j+1) b u v ≤
      (spliceP n j b u v-spliceN n j b u v)+1
    have lb : 0≤bitInt (u (j+1)) := by cases u (j+1) <;> decide
    have ub : bitInt (v (j+1))≤1 := by cases v (j+1) <;> decide
    omega)
  exact ⟨j,hj,sub_eq_zero.mp he⟩

def vPrefix (j : ℕ) (b c : ℕ → Bool) : ℤ :=
  ∑ i ∈ Finset.range j, (2:ℤ)^i * digit (b i) (c i) (c (i+1))

theorem splice_value (n j : ℕ) (b u v : ℕ → Bool) (h₀ : u 0=v 0) :
    vPrefix j b u + (vPrefix n b v + 2^n * bitInt (v n) - vPrefix j b v) +
      2^j*(adjustP (u j) (v j)-adjustN (u j) (v j)) =
      (∑ i ∈ Finset.range n, (2:ℤ)^i * bitInt (b i)) + bitInt (v 0) := by
  have hp := carry_value j b u
  have hq := carry_value j b v
  have ht := carry_value n b v
  rw [adjust_signed]
  rw [h₀] at hp
  unfold vPrefix
  linear_combination hp - hq + ht

end CoinSignedDual

#print axioms CoinSignedDual.balanced_splice
#print axioms CoinSignedDual.splice_value

namespace CoinSignedDual.Price

def Grid (a d : ℤ) (U : Offers) : Prop := ∀ {v s}, U v s → d ∣ v-a*s

theorem grid_move {a d c t : ℤ} {U : Offers}
    (h : Grid a d U) (hc : d ∣ c-a*t) : Grid a d (move U c t) := by
  intro v s hu
  rw [show v-a*s=((v-c)-a*(s-t))+(c-a*t) by ring]
  exact dvd_add (h hu) hc

theorem grid_either {a d : ℤ} {U V : Offers} (hu : Grid a d U) (hv : Grid a d V) :
    Grid a d (either U V) := by
  rintro v s (h|h)
  · exact hu h
  · exact hv h

theorem low_congruent {a d : ℤ} {U V : Offers} (hc : IsCoprime d a)
    (hu : Grid a d U) (hv : Grid a d V) (p : Profile U d) (q : Profile V d)
    (he : p.val=q.val) : d ∣ p.low-q.low := by
  apply hc.dvd_of_dvd_mul_left
  have hz := dvd_sub (hv q.low_mem) (hu p.low_mem)
  rw [he] at hz
  convert hz using 1 <;> ring

def middle (a d : ℤ) (U V : Offers) : Offers :=
  either (move U a 1) (move V (d-a) (-1))

def children (a d : ℤ) (U V : Offers) (bit : Bool) : Offers × Offers :=
  if bit then (middle a d U V,V) else (U,middle a d U V)

structure PairInv (a d : ℤ) (U V : Offers) where
  u : Profile U d
  v : Profile V d
  gu : Grid a d U
  gv : Grid a d V
  minSlope : v.low-u.low ≤ 1
  maxSlope : v.high-u.high ≤ 1
  gap : CoinSignedDual.GapAge a d (v.val-u.val) (v.high-u.low)

theorem initial_inv {a d : ℤ} (ha : 0 < a) (had : a < d) :
    Nonempty (PairInv a d (singleton 0 0) (singleton a 1)) := by
  refine ⟨⟨sing 0 0 d,sing a 1 d,?_,?_,by simp [sing],by simp [sing],?_⟩⟩
  · rintro v s ⟨rfl,rfl⟩; simp
  · rintro v s ⟨rfl,rfl⟩; simp
  · apply CoinSignedDual.gap_reset ha had <;> simp [sing]

theorem children_inv {a d : ℤ} (ha : 0 < a) (had : a < d) (hc : IsCoprime d a)
    {U V : Offers} (inv : PairInv a d U V) (bit : Bool) :
    Nonempty (PairInv a d (children a d U V bit).1 (children a d U V bit).2) := by
  let p := inv.u.shifted a 1
  let q := inv.v.shifted (d-a) (-1)
  have hp : Grid a d (move U a 1) := grid_move inv.gu (by simp)
  have hq : Grid a d (move V (d-a) (-1)) := grid_move inv.gv (by simp)
  have hg : Grid a d (middle a d U V) := grid_either hp hq
  have hl := inv.minSlope
  have hh := inv.maxSlope
  have hu := inv.u.bounds
  have hv := inv.v.bounds
  have hga := inv.gap
  obtain ⟨hlo,hhi,_⟩ := hga
  rcases lt_trichotomy p.val q.val with h | h | h
  · let m := p.leftOfLt q h
    have hw : inv.u.val+a < inv.v.val+(d-a) := h
    cases bit
    · change Nonempty (PairInv a d U (middle a d U V))
      refine ⟨⟨inv.u,m,inv.gu,hg,?_,?_,?_⟩⟩
      · change inv.u.low+1-inv.u.low ≤ 1; omega
      · change inv.u.high+1-inv.u.high ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.u.val+a-inv.u.val) (inv.u.high+1-inv.u.low)
        apply CoinSignedDual.gap_reset ha had <;> omega
    · change Nonempty (PairInv a d (middle a d U V) V)
      refine ⟨⟨m,inv.v,hg,inv.gv,?_,?_,?_⟩⟩
      · change inv.v.low-(inv.u.low+1) ≤ 1; omega
      · change inv.v.high-(inv.u.high+1) ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.v.val-(inv.u.val+a)) (inv.v.high-(inv.u.low+1))
        apply CoinSignedDual.gap_nonreset ha had (g:=inv.v.val-inv.u.val)
          (z:=inv.v.high-inv.u.low) (by omega) inv.gap <;> first | omega | ring_nf; simp
  · let m := p.tied q h (by change inv.v.low-1 ≤ inv.u.low+1; omega)
        (by change inv.v.high-1 ≤ inv.u.high+1; omega)
        (by have hz:=CoinSignedDual.gap_cross_floor inv.gap
            change inv.u.low+1 ≤ inv.v.high-1+d; omega)
        (low_congruent hc hp hq p q h)
    have hw : inv.u.val+a = inv.v.val+(d-a) := h
    cases bit
    · change Nonempty (PairInv a d U (middle a d U V))
      refine ⟨⟨inv.u,m,inv.gu,hg,?_,?_,?_⟩⟩
      · change inv.v.low+(-1)-inv.u.low ≤ 1; omega
      · change inv.u.high+1-inv.u.high ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.u.val+a-inv.u.val) (inv.u.high+1-inv.u.low)
        apply CoinSignedDual.gap_reset ha had <;> omega
    · change Nonempty (PairInv a d (middle a d U V) V)
      refine ⟨⟨m,inv.v,hg,inv.gv,?_,?_,?_⟩⟩
      · change inv.v.low-(inv.v.low+(-1)) ≤ 1; omega
      · change inv.v.high-(inv.u.high+1) ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.v.val-(inv.u.val+a)) (inv.v.high-(inv.v.low+(-1)))
        apply CoinSignedDual.gap_reset ha had <;> omega
  · let m := p.rightOfLt q h
    have hw : inv.v.val+(d-a) < inv.u.val+a := h
    cases bit
    · change Nonempty (PairInv a d U (middle a d U V))
      refine ⟨⟨inv.u,m,inv.gu,hg,?_,?_,?_⟩⟩
      · change inv.v.low+(-1)-inv.u.low ≤ 1; omega
      · change inv.v.high+(-1)-inv.u.high ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.v.val+(d-a)-inv.u.val) (inv.v.high+(-1)-inv.u.low)
        apply CoinSignedDual.gap_nonreset ha had (g:=inv.v.val-inv.u.val)
          (z:=inv.v.high-inv.u.low) (by omega) inv.gap <;> first | omega | ring_nf; simp
    · change Nonempty (PairInv a d (middle a d U V) V)
      refine ⟨⟨m,inv.v,hg,inv.gv,?_,?_,?_⟩⟩
      · change inv.v.low-(inv.v.low+(-1)) ≤ 1; omega
      · change inv.v.high-(inv.v.high+(-1)) ≤ 1; omega
      · change CoinSignedDual.GapAge a d (inv.v.val-(inv.v.val+(d-a))) (inv.v.high-(inv.v.low+(-1)))
        apply CoinSignedDual.gap_reset ha had <;> omega

def offers (a d : ℤ) : List Bool → Offers × Offers
  | [] => (singleton 0 0,singleton a 1)
  | b :: tail => let r := offers a d tail; children a d r.1 r.2 b

theorem word_inv {a d : ℤ} (ha : 0 < a) (had : a < d) (hc : IsCoprime d a) (w : List Bool) :
    Nonempty (PairInv a d (offers a d w).1 (offers a d w).2) := by
  induction w with
  | nil => exact initial_inv ha had
  | cons b w ih =>
    obtain ⟨inv⟩ := ih
    exact children_inv ha had hc inv b

end CoinSignedDual.Price

#print axioms CoinSignedDual.Price.children_inv
#print axioms CoinSignedDual.Price.word_inv

namespace CoinSignedDual.Price

abbrev Cost := ℤ × ℤ

def charge (a d : ℤ) (z : Cost) : ℤ := a*z.1 + (d-a)*z.2
def slope (z : Cost) : ℤ := z.1-z.2
def charged (a d : ℤ) (T : Finset Cost) : Offers :=
  fun v s => ∃ z ∈ T, charge a d z=v ∧ slope z=s

def shiftCost (T : Finset Cost) (p n : ℤ) : Finset Cost :=
  T.image fun z => (z.1+p,z.2+n)

def midCost (U V : Finset Cost) : Finset Cost := shiftCost U 1 0 ∪ shiftCost V 0 1

def costs : List Bool → Finset Cost × Finset Cost
  | [] => ({(0,0)},{(1,0)})
  | b::w =>
    let t := costs w
    if b then (midCost t.1 t.2,t.2) else (t.1,midCost t.1 t.2)

theorem charged_single (a d p n : ℤ) :
    charged a d {(p,n)} = singleton (a*p+(d-a)*n) (p-n) := by
  funext v s
  apply propext
  simp [charged,singleton,charge,slope,eq_comm]

theorem charged_shift (a d p n : ℤ) (T : Finset Cost) :
    charged a d (shiftCost T p n) = move (charged a d T) (a*p+(d-a)*n) (p-n) := by
  funext v s
  apply propext
  constructor
  · rintro ⟨z,hz,hv,hs⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨q,hq,?_,?_⟩
    · dsimp [charge] at hv ⊢
      linear_combination hv
    · dsimp [slope] at hs ⊢
      omega
  · rintro ⟨q,hq,hv,hs⟩
    refine ⟨(q.1+p,q.2+n), Finset.mem_image.mpr ⟨q,hq,rfl⟩,?_,?_⟩
    · dsimp [charge] at hv ⊢
      linear_combination hv
    · dsimp [slope] at hs ⊢
      omega

theorem charged_union (a d : ℤ) (U V : Finset Cost) :
    charged a d (U ∪ V) = either (charged a d U) (charged a d V) := by
  funext v s
  apply propext
  constructor
  · rintro ⟨z,hz,hv,hs⟩
    rcases Finset.mem_union.mp hz with h|h
    · exact Or.inl ⟨z,h,hv,hs⟩
    · exact Or.inr ⟨z,h,hv,hs⟩
  · rintro (⟨z,hz,hv,hs⟩|⟨z,hz,hv,hs⟩)
    · exact ⟨z,Finset.mem_union_left _ hz,hv,hs⟩
    · exact ⟨z,Finset.mem_union_right _ hz,hv,hs⟩

theorem charged_mid (a d : ℤ) (U V : Finset Cost) :
    charged a d (midCost U V) = middle a d (charged a d U) (charged a d V) := by
  simp [midCost,charged_union,charged_shift,middle]

theorem offers_costs (a d : ℤ) (w : List Bool) :
    (offers a d w).1 = charged a d (costs w).1 ∧ (offers a d w).2 = charged a d (costs w).2 := by
  induction w with
  | nil => simp [offers,costs,charged_single]
  | cons b w ih =>
    cases b <;> simp [offers,costs,children,charged_mid,ih.1,ih.2]

/-- Every lattice point on an exposed edge of the exact finite signed-payment set is attained. -/
theorem exposed_slope {a d : ℤ} (ha : 0 < a) (had : a < d) (hc : IsCoprime d a)
    (w : List Bool) {v s₁ s₂ s : ℤ}
    (hmin : ∀ z ∈ (costs w).1, v ≤ charge a d z)
    (h₁ : charged a d (costs w).1 v s₁)
    (h₂ : charged a d (costs w).1 v s₂)
    (hl : s₁ ≤ s) (hh : s ≤ s₂) (hgrid : d ∣ s-s₁) :
    charged a d (costs w).1 v s := by
  obtain ⟨inv⟩ := word_inv ha had hc w
  have hn := (offers_costs a d w).1
  have ho₁ : (offers a d w).1 v s₁ := by rw [hn]; exact h₁
  have ho₂ : (offers a d w).1 v s₂ := by rw [hn]; exact h₂
  have hp := inv.u.least ho₁
  have hm : charged a d (costs w).1 inv.u.val inv.u.low :=
    (congrFun (congrFun hn inv.u.val) inv.u.low).mp inv.u.low_mem
  obtain ⟨z,hz,hv,hs⟩ := hm
  have hrev := hmin z hz
  have heq : v=inv.u.val := by omega
  subst v
  have hx := (inv.u.slopes s₁).mp ho₁
  have hy := (inv.u.slopes s₂).mp ho₂
  obtain ⟨hl₁,_,hd₁⟩ := hx
  obtain ⟨_,hh₂,_⟩ := hy
  rw [←hn]
  apply (inv.u.slopes s).mpr
  refine ⟨le_trans hl₁ hl,le_trans hh hh₂,?_⟩
  rw [show s-inv.u.low=(s-s₁)+(s₁-inv.u.low) by ring]
  exact dvd_add hgrid hd₁

theorem integer_diagonal_on_edge {a d m : ℤ} (ha : 0 < a) (had : a < d) (hc : IsCoprime d a)
    (w : List Bool) {s₁ s₂ : ℤ} (hmin : ∀ z ∈ (costs w).1, d*m ≤ charge a d z)
    (h₁ : charged a d (costs w).1 (d*m) s₁) (h₂ : charged a d (costs w).1 (d*m) s₂)
    (hl : s₁ ≤ 0) (hh : 0 ≤ s₂) : (m,m) ∈ (costs w).1 := by
  obtain ⟨z,hz,hv,hs⟩ := h₁
  have hd : d ∣ 0-s₁ := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨z.2-m,?_⟩
    dsimp [charge] at hv
    dsimp [slope] at hs
    rw [←hs]
    linear_combination -hv
  obtain ⟨q,hq,hqv,hqs⟩ := exposed_slope ha had hc w hmin ⟨z,hz,hv,hs⟩ h₂ hl hh hd
  obtain ⟨p,n⟩ := q
  dsimp [charge] at hqv
  dsimp [slope] at hqs
  have heq : p=n := by omega
  subst p
  have hh' : d*(n-m)=0 := by linear_combination hqv
  rcases mul_eq_zero.mp hh' with hd0 | hz0
  · omega
  · have : n=m := by omega
    simpa [this] using hq

end CoinSignedDual.Price

#print axioms CoinSignedDual.Price.offers_costs
#print axioms CoinSignedDual.Price.exposed_slope
#print axioms CoinSignedDual.Price.integer_diagonal_on_edge

open Filter Set
open scoped Topology

namespace CoinSignedDual.Envelope

abbrev Cost := ℤ × ℤ

def slope (z : Cost) : ℝ := (z.1:ℝ)-z.2
def line (z : Cost) (t : ℝ) : ℝ := (z.2:ℝ)+t*slope z
def low (T : Finset Cost) (ne : T.Nonempty) (t : ℝ) : ℝ := T.inf' ne (fun z => line z t)

theorem cont_line (z : Cost) : Continuous (line z) := by unfold line; fun_prop
theorem cont_low (T : Finset Cost) (ne : T.Nonempty) : Continuous (low T ne) := by
  exact Continuous.finset_inf'_apply ne (fun z hz => cont_line z)

theorem low_le (T : Finset Cost) (ne : T.Nonempty) (t : ℝ) {z : Cost} (hz : z ∈ T) :
    low T ne t ≤ line z t := Finset.inf'_le _ hz

/-- From any interior maximum look a short distance in either direction. -/
theorem directional_witness (T : Finset Cost) (ne : T.Nonempty) {t s : ℝ}
    (ht : 0 < t ∧ t < 1) (hs : s=1 ∨ s= -1)
    (hm : ∀ x, 0 ≤ x → x ≤ 1 → low T ne x ≤ low T ne t) :
    ∃ z ∈ T, line z t=low T ne t ∧ s * slope z ≤ 0 := by
  by_contra hn
  have all : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z ∈ T, low T ne t < line z (t+s*x) := by
    apply (Filter.eventually_all_finset T).mpr
    intro z hz
    rcases lt_or_eq_of_le (low_le T ne t hz) with hlt|he
    · have c : Continuous fun x : ℝ => line z (t+s*x) := (cont_line z).comp (by fun_prop)
      have hc := c.continuousAt (x:=0)
      have hlim : Tendsto (fun x : ℝ => line z (t+s*x)) (𝓝[>] 0) (𝓝 (line z t)) := by
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact hlim.eventually_const_lt hlt
    · have hpos : 0 < s*slope z := by
        by_contra h
        exact hn ⟨z,hz,he.symm,le_of_not_gt h⟩
      have hright : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
      filter_upwards [hright] with x hx
      rw [he]
      have hm' := mul_pos hx hpos
      unfold line
      nlinarith
  have right : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have side : ∀ᶠ x in 𝓝[>] (0:ℝ), x < min t (1-t) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact eventually_lt_nhds (lt_min ht.1 (by linarith [ht.2]))
  obtain ⟨x,hx,hx',hx''⟩ := (right.and (side.and all)).exists
  have hdom : 0 ≤ t+s*x ∧ t+s*x ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
    rcases hs with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]
  have hgt : low T ne t < low T ne (t+s*x) := (Finset.lt_inf'_iff _).mpr hx''
  exact not_lt_of_ge (hm _ hdom.1 hdom.2) hgt

theorem maximizing_signs (T : Finset Cost) (ne : T.Nonempty)
    (higher : ∃ x ∈ Icc (0:ℝ) 1, max (low T ne 0) (low T ne 1) < low T ne x) :
    ∃ t, (0 < t ∧ t < 1) ∧ (∀ x, 0 ≤ x → x ≤ 1 → low T ne x ≤ low T ne t) ∧
      (∃ z∈T, line z t=low T ne t ∧ slope z ≤ 0) ∧
      (∃ z∈T, line z t=low T ne t ∧ 0 ≤ slope z) := by
  obtain ⟨t,ht,hbest⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (cont_low T ne).continuousOn
  have hb : ∀ x, 0 ≤ x → x ≤ 1 → low T ne x ≤ low T ne t := by
    intro x h₀ h₁
    exact hbest ⟨h₀,h₁⟩
  obtain ⟨x,hx,hx'⟩ := higher
  have hh := hb x hx.1 hx.2
  have htl : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with he|h
    · subst t; linarith [le_max_left (low T ne 0) (low T ne 1)]
    · exact h
  have htr : t < 1 := by
    rcases lt_or_eq_of_le ht.2 with h|he
    · exact h
    · subst t; linarith [le_max_right (low T ne 0) (low T ne 1)]
  refine ⟨t,⟨htl,htr⟩,hb,?_,?_⟩
  · simpa using directional_witness T ne ⟨htl,htr⟩ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hb
  · simpa using directional_witness T ne ⟨htl,htr⟩ (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hb

end CoinSignedDual.Envelope

#print axioms CoinSignedDual.Envelope.directional_witness
#print axioms CoinSignedDual.Envelope.maximizing_signs

namespace CoinSignedDual

def suffixPrice (a d : ℤ) (n j : ℕ) (b c : ℕ → Bool) : ℤ :=
  a*(posCost n b c - pPrefix j b c) + (d-a)*(negCost n b c - nPrefix j b c)

theorem splice_price {a d g : ℤ} {n j : ℕ} {b u v : ℕ → Bool}
    (ha : 0 ≤ a) (had : a ≤ d) (hg : a-d ≤ g ∧ g ≤ a)
    (hs : suffixPrice a d n j b v - suffixPrice a d n j b u =
       (bitInt (v j)-bitInt (u j))*g) :
    a*spliceP n j b u v + (d-a)*spliceN n j b u v ≤ a*posCost n b u + (d-a)*negCost n b u + d := by
  have hcost : a*spliceP n j b u v + (d-a)*spliceN n j b u v -
      (a*posCost n b u+(d-a)*negCost n b u) =
      (suffixPrice a d n j b v-suffixPrice a d n j b u) +
      a*adjustP (u j) (v j) + (d-a)*adjustN (u j) (v j) := by
    unfold spliceP spliceN suffixPrice
    ring
  rw [hs] at hcost
  cases hu : u j <;> cases hv : v j <;> simp [hu,hv,bitInt,adjustP,adjustN] at hcost <;> omega

theorem round_strict_optimum {a d m : ℤ} {n : ℕ} {b u v : ℕ → Bool}
    (ha : 0 < a) (had : a < d) (hu : Valid n b u) (hv : Valid n b v) (h₀ : u 0=v 0)
    (hpos : negCost n b u ≤ posCost n b u) (hneg : posCost n b v ≤ negCost n b v)
    (hprice : a*posCost n b u+(d-a)*negCost n b u < d*m)
    (hlocal : ∀j ≤ n, ∃g : ℤ, (a-d ≤ g ∧ g ≤ a) ∧
       suffixPrice a d n j b v-suffixPrice a d n j b u = (bitInt (v j)-bitInt (u j))*g) :
    ∃ j ≤ n, spliceP n j b u v = spliceN n j b u v ∧ spliceP n j b u v ≤ m := by
  obtain ⟨j,hj,he⟩ := balanced_splice hu hv h₀ hpos hneg
  obtain ⟨g,hg,hs⟩ := hlocal j hj
  have hx := splice_price (le_of_lt ha) (le_of_lt had) hg hs
  refine ⟨j,hj,he,?_⟩
  rw [←he] at hx
  by_contra hb
  have hc : d*(m+1) ≤ d*spliceP n j b u v :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith

end CoinSignedDual

#print axioms CoinSignedDual.splice_price
#print axioms CoinSignedDual.round_strict_optimum

namespace CoinSignedDual

def bits : List Bool → ℕ → Bool
  | [], _ => false
  | x::_, 0 => x
  | _::xs, i+1 => bits xs i

def prepend (c : Bool) (r : ℕ → Bool) : ℕ → Bool
  | 0 => c
  | i+1 => r i

theorem valid_prepend {x c : Bool} {w : List Bool} {r : ℕ → Bool}
    (hs : Step x c (r 0)) (ht : Valid w.length (bits w) r) :
    Valid (x::w).length (bits (x::w)) (prepend c r) := by
  intro i hi
  cases i with
  | zero => exact hs
  | succ i => exact ht i (by simp at hi; omega)

theorem pos_prepend (x c : Bool) (w : List Bool) (r : ℕ → Bool) :
    posCost (x::w).length (bits (x::w)) (prepend c r) =
    posCost w.length (bits w) r + posDigit x c (r 0) := by
  simp [posCost,Finset.sum_range_succ',bits,prepend]
  ring

theorem neg_prepend (x c : Bool) (w : List Bool) (r : ℕ → Bool) :
    negCost (x::w).length (bits (x::w)) (prepend c r) =
    negCost w.length (bits w) r + negDigit x c (r 0) := by
  simp [negCost,Finset.sum_range_succ',bits,prepend]

def port (w : List Bool) (c : Bool) : Finset Price.Cost :=
  if c then (Price.costs w).2 else (Price.costs w).1

theorem port_cons (x c : Bool) (w : List Bool) (z : Price.Cost) :
    z ∈ port (x::w) c ↔ ∃ e : Bool, Step x c e ∧
    ∃ r ∈ port w e, z = (r.1 + posDigit x c e, r.2 + negDigit x c e) := by
  cases x <;> cases c <;>
    simp [port,Price.costs,Price.midCost,Price.shiftCost,Step,bitInt,posDigit,negDigit,digit,
      Bool.exists_bool,eq_comm]
  all_goals
    constructor
    · intro hz
      exact ⟨z.1,z.2,hz,rfl⟩
    · rintro ⟨a,b,h,rfl⟩
      exact h

theorem port_nonempty (w : List Bool) (c : Bool) : (port w c).Nonempty := by
  induction w generalizing c with
  | nil => cases c <;> simp [port,Price.costs]
  | cons x w ih =>
    obtain ⟨r,hr⟩ := ih c
    exact ⟨_,(port_cons x c w _).mpr ⟨c,step_same x c,r,hr,rfl⟩⟩

theorem path_of_mem_port {w : List Bool} {c : Bool} {z : Price.Cost} (hz : z∈port w c) :
    ∃ r : ℕ → Bool, r 0=c ∧ Valid w.length (bits w) r ∧
      posCost w.length (bits w) r = z.1 ∧ negCost w.length (bits w) r = z.2 := by
  induction w generalizing c z with
  | nil =>
    refine ⟨fun _ => c,rfl,by simp [Valid],?_⟩
    cases c <;> simp [port,Price.costs] at hz <;> subst z <;> simp [posCost,negCost,bitInt]
  | cons x w ih =>
    obtain ⟨e,hs,r,hr,rfl⟩ := (port_cons x c w _).mp hz
    obtain ⟨q,hq₀,hq,hp,hn⟩ := ih hr
    refine ⟨prepend c q,rfl,valid_prepend (hq₀ ▸ hs) hq,?_,?_⟩
    · rw [pos_prepend,hp,hq₀]
    · rw [neg_prepend,hn,hq₀]

theorem mem_port_of_path (w : List Bool) (r : ℕ→Bool) (h : Valid w.length (bits w) r) :
    (posCost w.length (bits w) r,negCost w.length (bits w) r)∈port w (r 0) := by
  induction w generalizing r with
  | nil =>
    cases hc : r 0 <;> simp [port,Price.costs,posCost,negCost,hc,bitInt]
  | cons x w ih =>
    let tail := fun i => r (i+1)
    have ht : Valid w.length (bits w) tail := fun i hi => h (i+1) (by simp; omega)
    have hs : Step x (r 0) (tail 0) := h 0 (by simp)
    have he : prepend (r 0) tail = r := funext (fun i => by cases i <;> rfl)
    apply (port_cons x (r 0) w _).mpr
    refine ⟨tail 0,hs,_,ih tail ht,?_⟩
    have hp := pos_prepend x (r 0) w tail
    have hn := neg_prepend x (r 0) w tail
    rw [he] at hp hn
    exact Prod.ext hp hn

end CoinSignedDual

#print axioms CoinSignedDual.path_of_mem_port
#print axioms CoinSignedDual.mem_port_of_path

namespace CoinSignedDual.Price

def Reach (U V : Finset Cost) (p n : ℤ) : Prop :=
  ∀ z ∈ U, ∃ r ∈ V, r.1 ≤ z.1+p ∧ r.2 ≤ z.2+n

theorem neighbor_reach (w : List Bool) :
    Reach (costs w).1 (costs w).2 1 0 ∧ Reach (costs w).2 (costs w).1 0 1 := by
  induction w with
  | nil =>
    constructor <;> rintro z hz <;> simp [costs] at hz <;> subst z <;> simp [costs]
  | cons b w ih =>
    let U := (costs w).1
    let V := (costs w).2
    let M := midCost U V
    have hu : Reach U M 1 0 := by
      intro z hz
      exact ⟨(z.1+1,z.2+0),Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),le_rfl,le_rfl⟩
    have hv : Reach V M 0 1 := by
      intro z hz
      exact ⟨(z.1+0,z.2+1),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),le_rfl,le_rfl⟩
    cases b
    · refine ⟨hu,?_⟩
      change Reach M U 0 1
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        exact ⟨q,hq,by dsimp; omega,by dsimp; omega⟩
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨r,hr,h₁,h₂⟩ := ih.2 q hq
        exact ⟨r,hr,by dsimp; omega,by dsimp; omega⟩
    · refine ⟨?_,hv⟩
      change Reach M V 1 0
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨r,hr,h₁,h₂⟩ := ih.1 q hq
        exact ⟨r,hr,by dsimp; omega,by dsimp; omega⟩
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        exact ⟨q,hq,by dsimp; omega,by dsimp; omega⟩

end CoinSignedDual.Price

namespace CoinSignedDual

theorem adjust_port (w : List Bool) (u v : Bool) {z : Price.Cost} (hz : z∈port w v) :
    ∃ r∈port w u, r.1 ≤ z.1+adjustP u v ∧ r.2 ≤ z.2+adjustN u v := by
  rcases Price.neighbor_reach w with ⟨hf,hb⟩
  cases u <;> cases v
  · exact ⟨z,hz,by simp [adjustP],by simp [adjustN]⟩
  · simpa [port,adjustP,adjustN] using hb z hz
  · simpa [port,adjustP,adjustN] using hf z hz
  · exact ⟨z,hz,by simp [adjustP],by simp [adjustN]⟩

theorem prefix_extend {w : List Bool} {r : ℕ→Bool} {j : ℕ}
    (h : Valid w.length (bits w) r) (hj : j ≤ w.length) {z : Price.Cost}
    (hz : z ∈ port (w.drop j) (r j)) :
    (pPrefix j (bits w) r+z.1, nPrefix j (bits w) r+z.2) ∈ port w (r 0) := by
  induction j generalizing w r with
  | zero => simpa [pPrefix,nPrefix] using hz
  | succ j ih =>
    cases w with
    | nil => simp at hj
    | cons x w =>
      let q := fun i => r (i+1)
      have hq : Valid w.length (bits w) q := fun i hi => h (i+1) (by simp; omega)
      have hs : Step x (r 0) (q 0) := h 0 (by simp)
      have zmem : z ∈ port (w.drop j) (q j) := by simpa [q] using hz
      have htail := ih hq (by simp at hj; omega) zmem
      apply (port_cons x (r 0) w _).mpr
      refine ⟨q 0,hs,_,htail,?_⟩
      apply Prod.ext <;> simp [nPrefix,pPrefix,Finset.sum_range_succ',bits,q] <;> ring

theorem suffix_path {w : List Bool} {r : ℕ→Bool} (h : Valid w.length (bits w) r)
    (j : ℕ) (hj : j ≤ w.length) :
    (posCost w.length (bits w) r-pPrefix j (bits w) r,
     negCost w.length (bits w) r-nPrefix j (bits w) r) ∈ port (w.drop j) (r j) := by
  induction j generalizing w r with
  | zero => simpa [pPrefix,nPrefix] using mem_port_of_path w r h
  | succ j ih =>
    cases w with
    | nil => simp at hj
    | cons x w =>
      let q := fun i => r (i+1)
      have hq : Valid w.length (bits w) q := fun i hi => h (i+1) (by simp; omega)
      have hlen : j ≤ w.length := by simpa using hj
      have hrec := ih hq hlen
      have he : prepend (r 0) q = r := funext (fun i => by cases i <;> rfl)
      have hp:=pos_prepend x (r 0) w q
      have hn:=neg_prepend x (r 0) w q
      rw [he] at hp hn
      have hpp : pPrefix (j+1) (bits (x::w)) r = pPrefix j (bits w) q + posDigit x (r 0) (r 1) := by
        simp [pPrefix,Finset.sum_range_succ',bits,q] <;> ring
      have hnn : nPrefix (j+1) (bits (x::w)) r = nPrefix j (bits w) q + negDigit x (r 0) (r 1) := by
        simp [nPrefix,Finset.sum_range_succ',bits,q] <;> ring
      rw [hp,hn,hpp,hnn]
      change (posCost w.length (bits w) q + _ - (pPrefix j (bits w) q + _),
              negCost w.length (bits w) q + _ - (nPrefix j (bits w) q + _)) ∈ port (w.drop j) (q j)
      simpa only [show q 0 = r 1 from rfl,add_sub_add_right_eq_sub] using hrec

end CoinSignedDual

#print axioms CoinSignedDual.Price.neighbor_reach
#print axioms CoinSignedDual.prefix_extend
#print axioms CoinSignedDual.suffix_path

namespace CoinSignedDual

def pathCost (w : List Bool) (u : ℕ→Bool) : Price.Cost :=
  (posCost w.length (bits w) u, negCost w.length (bits w) u)

def BestPath (a d : ℤ) (w : List Bool) (u : ℕ→Bool) : Prop :=
  ∀ z∈port w (u 0), Price.charge a d (pathCost w u) ≤ Price.charge a d z

theorem suffix_best {a d : ℤ} {w : List Bool} {u : ℕ → Bool}
    (hu : Valid w.length (bits w) u) (hb : BestPath a d w u) {j : ℕ} (hj : j ≤ w.length)
    {z : Price.Cost} (hz : z∈port (w.drop j) (u j)) :
    suffixPrice a d w.length j (bits w) u ≤ Price.charge a d z := by
  have hc := hb _ (prefix_extend hu hj hz)
  simp only [Price.charge,pathCost,suffixPrice] at hc ⊢
  nlinarith only [hc]

theorem suffix_comp {a d : ℤ} {w : List Bool} {u v : ℕ→Bool} (ha : 0 ≤ a) (had : a ≤ d)
    (hu : Valid w.length (bits w) u) (hv : Valid w.length (bits w) v)
    (hb : BestPath a d w u) {j : ℕ} (hj : j ≤ w.length) :
    suffixPrice a d w.length j (bits w) u - suffixPrice a d w.length j (bits w) v ≤ a*adjustP (u j) (v j) + (d-a)*adjustN (u j) (v j) := by
  obtain ⟨r,hr,hp,hn⟩ := adjust_port (w.drop j) (u j) (v j) (suffix_path hv j hj)
  have h := suffix_best hu hb hj hr
  have h₁ := mul_le_mul_of_nonneg_left hp ha
  have h₂ := mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ d-a)
  dsimp [suffixPrice,Price.charge] at hp hn h h₁ h₂ ⊢
  nlinarith only [h,h₁,h₂]

theorem local_optimal_gap {a d : ℤ} {w : List Bool} {u v : ℕ→Bool}
    (ha : 0 ≤ a) (had : a ≤ d) (hu : Valid w.length (bits w) u) (hv : Valid w.length (bits w) v)
    (hbu : BestPath a d w u) (hbv : BestPath a d w v) {j : ℕ} (hj : j ≤ w.length) :
    ∃g : ℤ, (a-d ≤ g ∧ g ≤ a) ∧ suffixPrice a d w.length j (bits w) v -
      suffixPrice a d w.length j (bits w) u = (bitInt (v j)-bitInt (u j))*g := by
  have h₁ := suffix_comp ha had hu hv hbu hj
  have h₂ := suffix_comp ha had hv hu hbv hj
  let delta := suffixPrice a d w.length j (bits w) v - suffixPrice a d w.length j (bits w) u
  refine ⟨if u j then (if v j then 0 else -delta) else (if v j then delta else 0),?_,?_⟩ <;>
    cases he : u j <;> cases hf : v j <;>
    simp [he,hf,adjustP,adjustN,bitInt,delta] at h₁ h₂ ⊢ <;> omega

theorem canonical_splice {w : List Bool} {u v : ℕ → Bool} {j : ℕ}
    (hu : Valid w.length (bits w) u) (hv : Valid w.length (bits w) v) (hj : j ≤ w.length) :
    ∃ z ∈ port w (u 0), z.1 ≤ spliceP w.length j (bits w) u v ∧
                          z.2 ≤ spliceN w.length j (bits w) u v := by
  obtain ⟨r,hr,hp,hn⟩ := adjust_port (w.drop j) (u j) (v j) (suffix_path hv j hj)
  refine ⟨_,prefix_extend hu hj hr,?_,?_⟩
  · dsimp [spliceP] at hp ⊢; omega
  · dsimp [spliceN] at hn ⊢; omega

theorem strict_round_word {a d m : ℤ} (ha : 0 < a) (had : a < d) (w : List Bool)
    {x y : Price.Cost} (hx : x∈(Price.costs w).1) (hy : y∈(Price.costs w).1)
    (hsx : x.2 ≤ x.1) (hsy : y.1 ≤ y.2) (hv : Price.charge a d x=Price.charge a d y)
    (hmin : ∀z∈(Price.costs w).1, Price.charge a d x ≤ Price.charge a d z)
    (hprice : Price.charge a d x < d*m) :
    ∃ z ∈ (Price.costs w).1, z.1 ≤ m ∧ z.2 ≤ m := by
  have hx' : x∈port w false := hx
  have hy' : y∈port w false := hy
  obtain ⟨u,hu₀,hu,hup,hun⟩ := path_of_mem_port hx'
  obtain ⟨v,hv₀,hv',hvp,hvn⟩ := path_of_mem_port hy'
  have hbu : BestPath a d w u := by
    intro z hz
    rw [hu₀] at hz
    simpa [pathCost,hup,hun] using hmin z hz
  have hbv : BestPath a d w v := by
    intro z hz
    rw [hv₀] at hz
    have h:=hmin z hz
    rw [hv] at h
    simpa [pathCost,hvp,hvn] using h
  have hh : a*posCost w.length (bits w) u +(d-a)*negCost w.length (bits w) u < d*m := by
    simpa [Price.charge,hup,hun] using hprice
  obtain ⟨j,hj,he,hm⟩ := round_strict_optimum ha had hu hv' (hu₀.trans hv₀.symm)
    (by omega) (by omega) hh (fun j hj => local_optimal_gap (le_of_lt ha) (le_of_lt had)
      hu hv' hbu hbv hj)
  obtain ⟨z,hz,h₁,h₂⟩ := canonical_splice hu hv' hj
  rw [hu₀] at hz
  exact ⟨z,hz,by omega,by omega⟩

end CoinSignedDual

#print axioms CoinSignedDual.strict_round_word

namespace CoinSignedDual

structure Shape (U V : Finset Price.Cost) : Prop where
  left : ∀ z∈U, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ (z.1=0 → z.2=0)
  right : ∀ z∈V, 1 ≤ z.1 ∧ 0 ≤ z.2
  ordinary : ∃ z∈U, z.2=0
  one_left : ∃ z∈U, z.1 ≤ 1
  one_right : ∃ z∈V, z.1=1

theorem word_shape (w : List Bool) : Shape (Price.costs w).1 (Price.costs w).2 := by
  induction w with
  | nil => constructor <;> simp [Price.costs]
  | cons bit w ih =>
    let U := (Price.costs w).1
    let V := (Price.costs w).2
    let M := Price.midCost U V
    have hf : ∀ z∈M, 1 ≤ z.1 ∧ 0 ≤ z.2 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hu|hv
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
        have h:=ih.left x hx
        dsimp; omega
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        have h:=ih.right x hx
        dsimp; omega
    have ho : ∃ z∈M, z.2=0 := by
      obtain ⟨z,hz,hn⟩ := ih.ordinary
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),by dsimp; omega⟩
    have hp : ∃ z∈M, z.1=1 := by
      obtain ⟨z,hz,hn⟩ := ih.one_right
      exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),by dsimp; omega⟩
    cases bit
    · exact ⟨ih.left,hf,ih.ordinary,ih.one_left,hp⟩
    · refine ⟨?_,ih.right,ho,?_,ih.one_right⟩
      · intro z hz
        have h:=hf z hz
        omega
      · obtain ⟨z,hz,he⟩ := hp
        exact ⟨z,hz,by omega⟩

theorem rational_meeting {x y : Price.Cost} {t : ℝ}
    (hxy : Envelope.slope x < Envelope.slope y) (ht : Envelope.line x t=Envelope.line y t) :
    ∃ q : ℚ, (q:ℝ)=t := by
  let u : ℤ := x.2-y.2
  let v : ℤ := (y.1-y.2)-(x.1-x.2)
  have hv : (0:ℝ)<(v:ℝ) := by
    dsimp [v]
    push_cast
    simpa [Envelope.slope] using sub_pos.mpr hxy
  refine ⟨(u:ℚ)/(v:ℚ),?_⟩
  push_cast
  apply (div_eq_iff (ne_of_gt hv)).mpr
  dsimp [u,v]
  push_cast
  unfold Envelope.line Envelope.slope at ht
  nlinarith

theorem scaled_price {t : ℝ} {a d : ℤ} (ht : t*(d:ℝ)=a) (z : Price.Cost) :
    (d:ℝ)*Envelope.line z t = (Price.charge a d z:ℝ) := by
  calc (d:ℝ)*Envelope.line z t = d*z.2+(t*d)*(z.1-z.2) := by
        unfold Envelope.line Envelope.slope
        ring
       _ = _ := by rw [ht]; unfold Price.charge; push_cast; ring

theorem exact_balanced_threshold (w : List Bool) (m : ℤ) (hm : 2 ≤ m) :
    (¬∃ z∈(Price.costs w).1, z.1 ≤ m ∧ z.2 ≤ m) ↔
    ∃ t : ℝ, (0 < t ∧ t < 1) ∧ ∀ z∈(Price.costs w).1, (m:ℝ) < Envelope.line z t := by
  let T := (Price.costs w).1
  let ne : T.Nonempty := port_nonempty w false
  have shape := word_shape w
  constructor
  · intro hbad
    by_contra hnone
    obtain ⟨ord,hord,hor⟩ := shape.ordinary
    obtain ⟨one,hone,hon⟩ := shape.one_left
    have hf₀ : Envelope.low T ne 0 ≤ 0 := by
      have hh := Envelope.low_le T ne 0 hord
      simpa [Envelope.line,hor] using hh
    have hf₁ : Envelope.low T ne 1 ≤ 1 := by
      have hh := Envelope.low_le T ne 1 hone
      have hh' : Envelope.line one 1 = (one.1:ℝ) := by unfold Envelope.line Envelope.slope; ring
      rw [hh'] at hh
      exact hh.trans (by exact_mod_cast hon)
    have hhigh : (1:ℝ) < Envelope.low T ne (3/4) := by
      apply (Finset.lt_inf'_iff _).mpr
      intro z hz
      have h:=shape.left z hz
      have hb : ¬(z.1 ≤ m ∧ z.2 ≤ m) := fun hp => hbad ⟨z,hz,hp⟩
      have hp : 1 ≤ z.1 := by omega
      unfold Envelope.line Envelope.slope
      by_cases ha : 2 ≤ z.1
      · have h₂ : (2:ℝ) ≤ z.1 := by exact_mod_cast ha
        have h₀ : 0 ≤ (z.2:ℝ) := by exact_mod_cast h.2.1
        linarith
      · have hn : 3 ≤ z.2 := by omega
        have h₁ : (1:ℝ) ≤ z.1 := by exact_mod_cast hp
        have h₂ : (3:ℝ) ≤ z.2 := by exact_mod_cast hn
        linarith
    have hlarge : ∃ x∈Set.Icc (0:ℝ) 1, max (Envelope.low T ne 0) (Envelope.low T ne 1) <
        Envelope.low T ne x := ⟨3/4,by constructor <;> norm_num,
          lt_of_le_of_lt (max_le (by linarith) hf₁) hhigh⟩
    obtain ⟨t,hti,_,⟨x,hx,hxm,hsx⟩,⟨y,hy,hym,hsy⟩⟩ := Envelope.maximizing_signs T ne hlarge
    have hbound : Envelope.low T ne t ≤ (m:ℝ) := by
      by_contra hh
      exact hnone ⟨t,hti,fun z hz => (lt_of_not_ge hh).trans_le (Envelope.low_le T ne t hz)⟩
    have none_zero (z : Price.Cost) (hz : z∈T) (he : Envelope.line z t=Envelope.low T ne t) :
        Envelope.slope z≠0 := by
      intro heq
      have hline : Envelope.line z t=(z.2:ℝ) := by simp [Envelope.line,heq]
      have hzn : z.2 ≤ m := by exact_mod_cast (show (z.2:ℝ) ≤ m by linarith)
      have hzpn : z.1=z.2 := by exact_mod_cast (sub_eq_zero.mp heq)
      exact hbad ⟨z,hz,by omega,hzn⟩
    have hsep : Envelope.slope x < Envelope.slope y := by
      exact (lt_of_le_of_ne hsx (none_zero x hx hxm)).trans_le hsy
    obtain ⟨q,hqt⟩ := rational_meeting hsep (hxm.trans hym.symm)
    let a := q.num
    let d : ℤ := q.den
    have hd : (0:ℤ) < d := by dsimp [d]; exact_mod_cast q.den_pos
    have hdr : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
    have htd : t*(d:ℝ)=(a:ℝ) := by
      apply (eq_div_iff (ne_of_gt hdr)).mp
      rw [←hqt]
      exact Rat.cast_def q
    have ha : (0:ℤ) < a := by
      exact_mod_cast (show (0:ℝ)<(a:ℝ) by rw [←htd]; exact mul_pos hti.1 hdr)
    have had : a < d := by
      exact_mod_cast (show (a:ℝ)<(d:ℝ) by rw [←htd]; nlinarith [mul_pos (sub_pos.mpr hti.2) hdr])
    have hcop : IsCoprime d a := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa [a,d] using q.reduced.symm
    have hhxy : Price.charge a d y=Price.charge a d x := by
      exact_mod_cast (show (Price.charge a d y:ℝ)=(Price.charge a d x:ℝ) by
        rw [←scaled_price htd y,←scaled_price htd x,hym,hxm])
    have hmin : ∀z∈T, Price.charge a d y ≤ Price.charge a d z := by
      intro z hz
      exact_mod_cast (show (Price.charge a d y:ℝ) ≤ (Price.charge a d z:ℝ) by
        rw [←scaled_price htd y,←scaled_price htd z,hym]
        exact mul_le_mul_of_nonneg_left (Envelope.low_le T ne t hz) (le_of_lt hdr))
    have hval : Price.charge a d y ≤ d*m := by
      exact_mod_cast (show (Price.charge a d y:ℝ) ≤ (d:ℝ)*m by
        rw [←scaled_price htd y,hym]
        exact mul_le_mul_of_nonneg_left hbound (le_of_lt hdr))
    have hypos : y.2 ≤ y.1 := by exact_mod_cast (sub_nonneg.mp hsy)
    have hxneg : x.1 ≤ x.2 := by exact_mod_cast (sub_nonpos.mp hsx)
    rcases lt_or_eq_of_le hval with hl|he
    · exact hbad (strict_round_word ha had w hy hx hypos hxneg hhxy hmin hl)
    · have hq : (m,m)∈T := by
        apply Price.integer_diagonal_on_edge ha had hcop w
          (s₁:=Price.slope x) (s₂:=Price.slope y)
        · simpa [←he] using hmin
        · exact ⟨x,hx,hhxy.symm.trans he,rfl⟩
        · exact ⟨y,hy,he,rfl⟩
        · exact sub_nonpos.mpr hxneg
        · exact sub_nonneg.mpr hypos
      exact hbad ⟨(m,m),hq,le_rfl,le_rfl⟩
  · rintro ⟨t,ht,hϕ⟩ ⟨z,hz,hp,hn⟩
    have hmark := hϕ z hz
    have hp' : (z.1:ℝ) ≤ m := by exact_mod_cast hp
    have hn' : (z.2:ℝ) ≤ m := by exact_mod_cast hn
    unfold Envelope.line Envelope.slope at hmark
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') ht.1.le,
               mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr ht.2.le)]

end CoinSignedDual

#print axioms CoinSignedDual.exact_balanced_threshold
