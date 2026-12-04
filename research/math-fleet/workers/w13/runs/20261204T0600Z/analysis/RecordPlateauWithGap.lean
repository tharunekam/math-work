module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

/-! Records of m + tau(m) at endpoints satisfying the Erdos 647 inequality. -/

@[expose] public section

namespace W13RecordPlateau

open ArithmeticFunction.sigma

/-- The canonical endpoint inequality. -/
def Good (n : ℕ) : Prop := (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2

def score (m : ℕ) : ℕ := m + m.divisors.card

/-- The maximum over indices strictly below n, with value zero at the empty range. -/
def runningMax (n : ℕ) : ℕ := (Finset.range n).sup score

def IsRecord (r : ℕ) : Prop := runningMax r < score r

def ConsecutiveRecords (r n : ℕ) : Prop :=
  r<n ∧ IsRecord r ∧ IsRecord n ∧ ∀ m, r<m → m<n → ¬IsRecord m

theorem good_iff_runningMax (n : ℕ) : Good n ↔ runningMax n ≤ n+2 := by
  rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove, runningMax, Finset.sup_le_iff]
  constructor
  · intro h m hm
    simpa [score, ArithmeticFunction.sigma_zero_apply] using h ⟨m, Finset.mem_range.mp hm⟩
  · intro h m
    simpa [score, ArithmeticFunction.sigma_zero_apply] using h (m:ℕ) (Finset.mem_range.mpr m.isLt)

theorem score_le_runningMax {m n : ℕ} (h : m<n) : score m ≤ runningMax n :=
  Finset.le_sup (f:=score) (Finset.mem_range.mpr h)

theorem runningMax_mono : Monotone runningMax := by
  intro a b hab
  apply Finset.sup_le
  intro m hm
  exact score_le_runningMax ((Finset.mem_range.mp hm).trans_le hab)

theorem runningMax_succ (n : ℕ) : runningMax (n+1) = max (runningMax n) (score n) := by
  simp [runningMax, Finset.range_add_one, max_comm]

/-- Paired-divisor lemma from upstream reduction R3, Git blob
619f34e412ed0e90e4150fc5df614430fd672e63. -/
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

private theorem wheel_tau : (360360:ℕ).divisors.card=192 := by
  change (8*(9*(5*(7*(11*13)))):ℕ).divisors.card=192
  rw [(show Nat.Coprime 8 (9*(5*(7*(11*13)))) by decide).card_divisors_mul,
    (show Nat.Coprime 9 (5*(7*(11*13))) by decide).card_divisors_mul,
    (show Nat.Coprime 5 (7*(11*13)) by decide).card_divisors_mul,
    (show Nat.Coprime 7 (11*13) by decide).card_divisors_mul,
    (show Nat.Coprime 11 13 by decide).card_divisors_mul]
  decide

private theorem lower_at_shift {k n : ℕ} (hkn : k≤n) (hdiv : k ∣ n)
    (hsq : k*k < n-k) (hmargin : k+2 ≤ 2*k.divisors.card) :
    n+2 ≤ score (n-k) := by
  have h := divisor_pair_lower (Nat.dvd_sub hdiv (dvd_refl k)) hsq
  unfold score
  omega

/-- Three predecessors of a sufficiently large wheel multiple each reach n+2. -/
theorem wheel_score_lower {n k : ℕ} (hlarge : 42<n) (hw : 360360 ∣ n)
    (hk : k=2 ∨ k=4 ∨ k=6) : n+2 ≤ score (n-k) := by
  rcases hk with rfl | rfl | rfl
  · exact lower_at_shift (by omega) ((by decide : 2 ∣ 360360).trans hw) (by omega) (by decide)
  · exact lower_at_shift (by omega) ((by decide : 4 ∣ 360360).trans hw) (by omega) (by decide)
  · exact lower_at_shift (by omega) ((by decide : 6 ∣ 360360).trans hw) (by omega) (by decide)

/-- A good endpoint attains equality in the three indicated shift budgets. -/
theorem wheel_shift_saturation {n k : ℕ} (hlarge : 42<n) (hw : 360360 ∣ n)
    (hg : Good n) (hk : k=2 ∨ k=4 ∨ k=6) :
    score (n-k)=n+2 ∧ (n-k).divisors.card=k+2 := by
  have hl := wheel_score_lower hlarge hw hk
  have hlt : n-k<n := by rcases hk with h|h|h <;> omega
  have hu := (score_le_runningMax hlt).trans ((good_iff_runningMax n).mp hg)
  have heq := Nat.le_antisymm hu hl
  refine ⟨heq,?_⟩
  unfold score at heq
  rcases hk with h|h|h <;> omega

/-- Any predecessor reaching the endpoint budget starts a plateau extending through n. -/
theorem plateau_of_predecessor {n m j : ℕ} (hg : Good n) (htie : n+2 ≤ score m)
    (hmj : m<j) (hjn : j≤n) : runningMax j=n+2 := by
  exact Nat.le_antisymm ((runningMax_mono hjn).trans ((good_iff_runningMax n).mp hg))
    (htie.trans (score_le_runningMax hmj))

/-- The predecessor maximum is constant throughout all six positions n-5 through n. -/
theorem wheel_plateau {n j : ℕ} (hlarge : 42<n) (hw : 360360 ∣ n) (hg : Good n)
    (hlo : n-5 ≤ j) (hhi : j ≤ n) : runningMax j=n+2 := by
  exact plateau_of_predecessor hg (wheel_score_lower (k:=6) hlarge hw (Or.inr (Or.inr rfl)))
    (by omega) hhi

/-- The next predecessor maximum is the endpoint score and jumps by at least 190. -/
theorem wheel_record_jump {n : ℕ} (hlarge : 42<n) (hw : 360360 ∣ n) (hg : Good n) :
    IsRecord n ∧ runningMax (n+1)=score n ∧ runningMax n+190≤runningMax (n+1) := by
  have h0 : n≠0 := by omega
  have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd h0 hw)
  rw [wheel_tau] at hcard
  have hr := wheel_plateau hlarge hw hg (show n-5≤n by omega) (Nat.le_refl n)
  have hscore : runningMax n+190≤score n := by unfold score; omega
  have hs : IsRecord n := by unfold IsRecord; omega
  have hnext : runningMax (n+1)=score n := by
    rw [runningMax_succ, max_eq_right (Nat.le_of_lt hs)]
  exact ⟨hs,hnext,hnext ▸ hscore⟩

private theorem previous_record {n : ℕ} (hp : 0<runningMax n) :
    ∃ r, r<n ∧ IsRecord r ∧ score r=runningMax n ∧
      ∀ m, r<m → m<n → ¬IsRecord m := by
  induction n with
  | zero => simp [runningMax] at hp
  | succ n ih =>
    by_cases hr : IsRecord n
    · have heq : runningMax (n+1)=score n := by
        rw [runningMax_succ, max_eq_right (Nat.le_of_lt hr)]
      exact ⟨n,by omega,hr,heq.symm,by intro m h1 h2; omega⟩
    · have hle : score n≤runningMax n := Nat.le_of_not_gt hr
      have heq : runningMax (n+1)=runningMax n := by rw [runningMax_succ, max_eq_left hle]
      obtain ⟨r,hrt,hrec,hs,hgap⟩ := ih (heq ▸ hp)
      refine ⟨r,by omega,hrec,hs.trans heq.symm,?_⟩
      intro m hrm hmn
      by_cases hm : m=n
      · exact hm ▸ hr
      · exact hgap m hrm (by omega)

private theorem between_records {r n : ℕ} (hlt : r<n) (hr : IsRecord r)
    (hgap : ∀ m, r<m → m<n → ¬IsRecord m) : runningMax n=score r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : r=n
    · subst r
      rw [runningMax_succ,max_eq_right (Nat.le_of_lt hr)]
    · have hrn : r<n := by omega
      have hm := hgap n hrn (by omega)
      have hle : score n≤runningMax n := Nat.le_of_not_gt hm
      rw [runningMax_succ,max_eq_left hle]
      exact ih hrn (fun m h1 h2 => hgap m h1 (by omega))

/-- Good wheel endpoints are exactly the next strict records whose previous
strict record had value n+2. The preceding record can occur before n-6. -/
theorem wheel_good_iff_consecutive_records {n : ℕ} (hlarge : 42<n) (hw : 360360 ∣ n) :
    Good n ↔ ∃ r, ConsecutiveRecords r n ∧ score r=n+2 := by
  constructor
  · intro hg
    have hvalue := wheel_plateau hlarge hw hg (show n-5≤n by omega) (Nat.le_refl n)
    obtain ⟨r,hrn,hr,heq,hgap⟩ := previous_record (show 0<runningMax n by omega)
    exact ⟨r,⟨hrn,hr,(wheel_record_jump hlarge hw hg).1,hgap⟩,heq.trans hvalue⟩
  · rintro ⟨r,⟨hlt,hr,_,hgap⟩,hvalue⟩
    exact (good_iff_runningMax n).mpr ((between_records hlt hr hgap).trans hvalue).le

#print axioms good_iff_runningMax
#print axioms wheel_shift_saturation
#print axioms plateau_of_predecessor
#print axioms wheel_plateau
#print axioms wheel_record_jump
#print axioms wheel_good_iff_consecutive_records


/-- An even integer at least six has four positive divisors. -/
private theorem four_le_tau_of_even {u : ℕ} (hu : 6 ≤ u) (he : 2 ∣ u) :
    4 ≤ u.divisors.card := by
  have h := divisor_pair_lower he (show 2*2 < u by omega)
  have two : (2:ℕ).divisors.card=2 := by decide
  omega

/-- A large odd endpoint has a predecessor of score at least three above it. -/
private theorem odd_runningMax_lower {u : ℕ} (hu : 7 ≤ u) (ho : ¬2 ∣ u) :
    u+3 ≤ runningMax u := by
  have ht := four_le_tau_of_even (u:=u-1) (by omega) (by omega)
  have hm := score_le_runningMax (show u-1<u by omega)
  unfold score at hm
  omega

/-- Independently of any wheel, consecutive strict records after 6 are
separated by at most the divisor count of the first record minus two. -/
theorem consecutive_record_gap_le {r s : ℕ} (hl : 7≤r)
    (hpair : ConsecutiveRecords r s) : s-r ≤ r.divisors.card-2 := by
  obtain ⟨hrs,hr,_,hgap⟩ := hpair
  have ht : 4≤r.divisors.card := by
    by_cases he : 2 ∣ r
    · exact four_le_tau_of_even (by omega) he
    · have hu := odd_runningMax_lower hl he
      change runningMax r < r+r.divisors.card at hr
      omega
  let u := score r-2
  have hru : r<u := by dsimp [u,score]; omega
  have hu7 : 7≤u := by omega
  by_contra! bad
  have hus : u<s := by dsimp [u,score]; omega
  have hval : runningMax u=score r := between_records hru hr (fun m hrm hmu =>
    hgap m hrm (hmu.trans hus))
  have hlow : runningMax u=u+2 := by dsimp [u,score] at hval ⊢; omega
  have hev : 2∣u := by
    by_contra odd
    have hh := odd_runningMax_lower hu7 odd
    omega
  have hcard := four_le_tau_of_even (by omega : 6≤u) hev
  have hrec : IsRecord u := by
    change runningMax u < u+u.divisors.card
    omega
  exact hgap u hru hus hrec

#print axioms consecutive_record_gap_le

end W13RecordPlateau
