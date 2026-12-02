module

public import A350417EventTrace
public import A350417MaskRefine
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace A350417.Event

/-- Future releases at positive offsets, each in one base-64 digit. -/
def packCal (n t : Nat) (c : Nat → Nat) : Nat :=
  ∑ j ∈ Finset.range n, c (t+j+1) * 64^(j+1)

/-- Contribution made by square sides beginning now. -/
def sizeCal (S : Finset Nat) : Nat := ∑ s ∈ S, s * 64^s

/-- The current free width and the widths due in the next n slots partition the strip. -/
def CalOK (n t F : Nat) (c : Nat → Nat) : Prop :=
  F + (∑ j ∈ Finset.range n, c (t+j+1)) = n ∧ ∀ k, n < k → c (t+k) = 0

theorem CalOK.initial (n : Nat) : CalOK n 0 n (fun _ => 0) := by simp [CalOK]

theorem packCal_zero (n t : Nat) : packCal n t (fun _ => 0) = 0 := by simp [packCal]

private theorem weighted_addRelease (n t : Nat) (c w : Nat → Nat) (S : Finset Nat)
    (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) :
    (∑ j ∈ Finset.range n, addRelease c t S (t+j+1) * w (j+1)) =
      (∑ j ∈ Finset.range n, c (t+j+1) * w (j+1)) + ∑ s ∈ S, s * w s := by
  simp only [addRelease, Nat.add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have ⟨pos,upper⟩ := bounds s hs
  have ix : s-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem (s-1) ix]
  · have h : s-1+1 = s := by omega
    have he : t+s = t+(s-1)+1 := by omega
    simp [h,he]
  · intro j _ ne
    have he : t+s ≠ t+j+1 := by omega
    simp [he]

theorem packCal_addRelease {n t : Nat} (c : Nat → Nat) (S : Finset Nat)
    (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) :
    packCal n t (addRelease c t S) = packCal n t c + sizeCal S :=
  weighted_addRelease n t c (fun s => 64^s) S bounds

private def encoded (base n t : Nat) (c : Nat → Nat) :=
  ∑ j ∈ Finset.range n, c (t+j+1) * base^(j+1)

private theorem encoded_next (base n t : Nat) (c : Nat → Nat) :
    encoded base (n+1) t c = base * (c (t+1) + encoded base n (t+1) c) := by
  unfold encoded
  rw [Finset.sum_range_succ', Nat.mul_add, Finset.mul_sum]
  simp only [Nat.zero_add, pow_one, Nat.add_zero]
  rw [Nat.add_comm (∑ j ∈ Finset.range n, c (t+(j+1)+1) * base^(j+1+1))]
  congr 1
  · exact Nat.mul_comm _ _
  · apply Finset.sum_congr rfl
    intro j _
    rw [show t+(j+1)+1 = t+1+j+1 by omega, pow_succ base (j+1)]
    ac_rfl

private theorem encoded_head {base n t : Nat} {c : Nat → Nat}
    (support : ∀ k, n < k → c (t+k) = 0) :
    encoded base n t c = base * (c (t+1) + encoded base n (t+1) c) := by
  rw [← encoded_next]
  unfold encoded
  rw [Finset.sum_range_succ]
  have z := support (n+1) (by omega)
  simp [Nat.add_assoc] at z ⊢
  simp [z]

private theorem encoded_first {base n t : Nat} {c : Nat → Nat} (d : Nat)
    (support : ∀ k, n < k → c (t+k) = 0)
    (gap : ∀ k, 0 < k → k < d+1 → c (t+k) = 0) :
    encoded base n t c = base^(d+1) * (c (t+(d+1)) + encoded base n (t+(d+1)) c) := by
  induction d generalizing t with
  | zero => simpa using encoded_head (base := base) support
  | succ d ih =>
    have z : c (t+1) = 0 := gap 1 (by omega) (by omega)
    have tail (k : Nat) (hk : n < k) : c (t+1+k) = 0 := by
      rw [show t+1+k = t+(k+1) by omega]
      exact support _ (by omega)
    have gap' (k : Nat) (hk : 0 < k) (hd : k < d+1) : c (t+1+k) = 0 := by
      rw [show t+1+k = t+(k+1) by omega]
      exact gap _ (by omega) (by omega)
    rw [encoded_head (base := base) support, z, Nat.zero_add, ih tail gap',
      show t+1+(d+1)=t+(d+1+1) by omega, pow_succ base (d+1)]
    ac_rfl

private theorem encoded_at {base n t u : Nat} {c : Nat → Nat} (step : t < u)
    (support : ∀ k, n < k → c (t+k) = 0)
    (gap : ∀ j, t < j → j < u → c j = 0) :
    encoded base n t c = base^(u-t) * (c u + encoded base n u c) := by
  have diff : 0 < u-t := by omega
  obtain ⟨d,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt diff)
  have eq : t+(d+1)=u := by omega
  rw [h,← eq]
  apply encoded_first d support
  intro k hk hd
  exact gap _ (by omega) (by omega)

private theorem support_after {n t F : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (k : Nat) (hk : n < k) :
    addRelease c t S (t+k) = 0 := by
  rw [addRelease,ok.2 k hk,Nat.zero_add]
  apply Finset.sum_eq_zero
  intro s hs
  have := (bounds s hs).2
  exact if_neg (by omega)

private theorem mass_after {n t F : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (fill : (∑ s ∈ S, s) = F) :
    (∑ j ∈ Finset.range n, addRelease c t S (t+j+1)) = n := by
  have e := weighted_addRelease n t c (fun _ => 1) S bounds
  simp only [Nat.mul_one,fill] at e
  exact e.trans ((Nat.add_comm _ _).trans ok.1)

/-- Filling the free width keeps *each* future release below the base when n < 64. -/
theorem CalOK.post_width_le {n t F : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (fill : (∑ s ∈ S, s) = F)
    {k : Nat} (positive : 0 < k) : addRelease c t S (t+k) ≤ n := by
  by_cases inWindow : k ≤ n
  · have ix : k-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have split := Finset.sum_erase_add (Finset.range n) (fun j => addRelease c t S (t+j+1)) ix
    rw [show t+(k-1)+1=t+k by omega,mass_after ok S bounds fill] at split
    omega
  · rw [support_after ok S bounds k (by omega)]
    exact Nat.zero_le _

theorem CalOK.next {n t F u : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (fill : (∑ s ∈ S, s) = F)
    (step : t < u) (gap : ∀ j, t < j → j < u → addRelease c t S j = 0) :
    CalOK n u (addRelease c t S u) (addRelease c t S) := by
  have tail := support_after ok S bounds
  have amount := mass_after ok S bounds fill
  have shift := encoded_at (base := 1) step tail gap
  simp [encoded] at shift
  constructor
  · exact shift.symm.trans amount
  · intro k hk
    rw [show u+k=t+(u-t+k) by omega]
    exact tail _ (by omega)

private theorem packCal_mod (n t : Nat) (c : Nat → Nat) : packCal n t c % 64 = 0 := by
  have mult : packCal n t c = 64 * (∑ j ∈ Finset.range n, c (t+j+1) * 64^j) := by
    unfold packCal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ac_rfl
  simp [mult]

/-- The low digit after advancing is the released width; the remaining word is the next calendar. -/
theorem packed_advance {n t F u : Nat} {c : Nat → Nat} (ok : CalOK n t F c) (small : n < 64)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (fill : (∑ s ∈ S, s) = F)
    (step : t < u) (gap : ∀ j, t < j → j < u → addRelease c t S j = 0) :
    let z := packCal n t c + sizeCal S
    let shifted := z / 64^(u-t)
    shifted % 64 = addRelease c t S u ∧
      shifted - shifted % 64 = packCal n u (addRelease c t S) := by
  let post := addRelease c t S
  have next := ok.next S bounds fill step gap
  have cap := next.1
  have lt : post u < 64 := by dsimp [post]; omega
  have e := encoded_at (base := 64) step (support_after ok S bounds) gap
  change packCal n t post = 64^(u-t) * (post u + packCal n u post) at e
  have z : (packCal n t c + sizeCal S) / 64^(u-t) = post u + packCal n u post := by
    rw [← packCal_addRelease c S bounds]
    change packCal n t post / 64^(u-t) = _
    rw [e,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<64))]
  have digit : (post u + packCal n u post) % 64 = post u := by
    rw [Nat.add_mod,packCal_mod,Nat.mod_eq_of_lt lt]
    simp [Nat.mod_eq_of_lt lt]
  change _ % 64 = post u ∧ _ - _ % 64 = packCal n u post
  rw [z,digit]
  omega

private theorem firstDigit_pow (d fuel z : Nat) (enough : d ≤ fuel) (nz : z % 64 ≠ 0) :
    Numeric.firstDigit fuel (64^d*z) = d := by
  induction d generalizing fuel with
  | zero => cases fuel <;> simp [Numeric.firstDigit,nz]
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [show 64^(d+1)*z=64*(64^d*z) by rw [pow_succ]; ac_rfl]
      simp [Numeric.firstDigit, ih fuel (by omega)]
      omega

/-- The bounded digit scan recovers the mathematical first nonzero release. -/
theorem packed_firstDigit {n t F u : Nat} {c : Nat → Nat} (ok : CalOK n t F c) (small : n < 64)
    (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n) (fill : (∑ s ∈ S, s) = F)
    (step : t < u) (pos : 0 < addRelease c t S u)
    (gap : ∀ j, t < j → j < u → addRelease c t S j = 0) :
    Numeric.firstDigit (n+1) (packCal n t c + sizeCal S) = u-t := by
  let post := addRelease c t S
  have next := ok.next S bounds fill step gap
  have cap := next.1
  have lt : post u < 64 := by dsimp [post]; omega
  have bounded : u-t ≤ n := by
    by_contra! far
    have no := support_after ok S bounds (u-t) far
    rw [show t+(u-t)=u by omega] at no
    omega
  have e := encoded_at (base := 64) step (support_after ok S bounds) gap
  change packCal n t post = 64^(u-t) * (post u + packCal n u post) at e
  rw [← packCal_addRelease c S bounds]
  change Numeric.firstDigit (n+1) (packCal n t post) = u-t
  rw [e]
  apply firstDigit_pow _ _ _ (by omega)
  rw [Nat.add_mod,packCal_mod,Nat.mod_eq_of_lt lt]
  simp only [Nat.add_zero,Nat.mod_eq_of_lt lt]
  exact Nat.ne_of_gt pos

/-- Positive width guarantees that a filled calendar has a first future positive release. -/
private theorem exists_release {n t F : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (hn : 0<n) (S : Finset Nat) (bounds : ∀ s ∈ S, 0 < s ∧ s ≤ n)
    (fill : (∑ s ∈ S, s) = F) :
    ∃ u, t < u ∧ 0 < addRelease c t S u ∧ ∀ j, t<j → j<u → addRelease c t S j=0 := by
  classical
  have any : ∃ u, t<u ∧ 0<addRelease c t S u := by
    by_contra! none
    have mass := mass_after ok S bounds fill
    have zero : (∑ j ∈ Finset.range n, addRelease c t S (t+j+1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Nat.eq_zero_of_le_zero (none _ (by omega))
    omega
  obtain ⟨st,ps⟩ := Nat.find_spec any
  refine ⟨Nat.find any,st,ps,?_⟩
  intro j later earlier
  have none := Nat.find_min any earlier
  by_contra! positive
  exact none ⟨later,by omega⟩

theorem packed_terminal_iff {n t F H : Nat} {c : Nat → Nat} (ok : CalOK n t F c)
    (small : n < 64) (hn : 0<n) (S : Finset Nat) (bounds : ∀ s ∈ S, 0<s ∧ s≤n)
    (fill : (∑ s ∈ S,s)=F) :
    (∀ j, t<j → j<H → addRelease c t S j=0) ↔
      H ≤ t + Numeric.firstDigit (n+1) (packCal n t c + sizeCal S) := by
  obtain ⟨u,step,pos,gap⟩ := exists_release ok hn S bounds fill
  rw [packed_firstDigit ok small S bounds fill step pos gap]
  constructor
  · intro zeros
    by_contra! early
    have eq := zeros u step (by omega)
    omega
  · intro hu j tj jH
    exact gap j tj (by omega)

/-- The base-64 representation discharges every temporal arithmetic assumption of the checker. -/
def concreteCalendar {n H : Nat} (small : n < 64) : CalendarSpec n H where
  pack := packCal n
  sizeCode := sizeCal
  ok := CalOK n
  terminal := by
    intro t F c S ok nonempty bounds fill _ gap
    have sides := fun s hs => And.intro (bounds s hs).1 (Nat.le_of_lt (bounds s hs).2)
    obtain ⟨s,hs⟩ := nonempty
    have hn := (bounds s hs).2
    exact (packed_terminal_iff ok small (by omega) S sides fill).mp gap
  step := by
    intro t F c S u ok _ bounds fill st _ pos gap
    have sides := fun s hs => And.intro (bounds s hs).1 (Nat.le_of_lt (bounds s hs).2)
    have first := packed_firstDigit ok small S sides fill st pos gap
    have advance := packed_advance ok small S sides fill st gap
    dsimp only
    rw [first]
    exact ⟨by omega,advance.1,advance.2,ok.next S sides fill st gap⟩

#print axioms concreteCalendar
#print axioms packCal_addRelease
#print axioms CalOK.post_width_le
#print axioms CalOK.next
#print axioms packed_advance
#print axioms packed_firstDigit
#print axioms packed_terminal_iff
end A350417.Event
