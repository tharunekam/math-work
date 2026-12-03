import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1


/-! The bitmask invariants and arithmetic-progression recognition are adapted
from the merged W(3,15) midpoint checker (blob d19132d916ee88e240cc7943725ae4491ee4f6f7).
The finite search below selects a shortest uncovered fifteen-term progression.
The endpoint transfer follows the registered reduction for the gap (108,120).
-/
namespace OMA.W315Gap112

private def board : Nat := 218
private def stride : Nat := 9

private def point (p : Nat) : Nat := 1 <<< (stride * p)

private structure State where
  candidates : Nat
  marked : Nat
  reflected : Nat
  doubled : Nat
  evenHalf : Nat
  oddHalf : Nat
  deriving DecidableEq

private def erase (s : State) (p : Nat) : State :=
  {s with candidates := s.candidates ^^^ (s.candidates &&& point p)}

private def avoid (s : State) (p : Nat) : Nat :=
  ((s.reflected <<< (2*stride*p)) >>> (stride*(board-1))) |||
    (s.doubled >>> (stride*p)) |||
    ((if p%2=0 then s.evenHalf else s.oddHalf) <<< (stride*((p+1)/2)))

private def choose (s : State) (p : Nat) : State :=
  let q := point p
  let unavailable := avoid s p
  ⟨(s.candidates ^^^ (s.candidates &&& unavailable)) ||| q,
   s.marked ||| q,
   s.reflected ||| point (board-1-p),
   s.doubled ||| point (2*p),
   if p%2=0 then s.evenHalf ||| point (p/2) else s.evenHalf,
   if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf⟩

private def blankMask : Nat := 0x201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201000000001008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201

private def initial : State := choose (choose (choose ⟨blankMask, 0, 0, 0, 0, 0⟩ 108) 112) 217

private def HasRed (c : Nat → Bool) (p : Nat) : Prop := p < board ∧ c p = true

private def NoRedTriples (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2*d < board →
    ¬(c a = true ∧ c (a+d) = true ∧ c (a+2*d) = true)

private def NoBlueRuns (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+14*d < board → ∃ t : Fin 15, c (a+t.val*d) = true

private lemma no_red_middle {c : Nat → Bool} (h : NoRedTriples c)
    {p q r : Nat} (hp : HasRed c p) (hq : HasRed c q) (hr : HasRed c r)
    (he : p + q = 2*r) (hne : p ≠ q) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have mid : p + (r-p) = r := by omega
    have last : p + 2*(r-p) = q := by omega
    exact h p (r-p) (by omega) (last.symm ▸ hq.1)
      ⟨hp.2, mid.symm ▸ hr.2, last.symm ▸ hq.2⟩
  · have mid : q + (r-q) = r := by omega
    have last : q + 2*(r-q) = p := by omega
    exact h q (r-q) (by omega) (last.symm ▸ hp.1)
      ⟨hq.2, mid.symm ▸ hr.2, last.symm ▸ hp.2⟩
private lemma pointBit (p i : Nat) : (point p).testBit i = decide (stride*p = i) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private structure Compatible (s : State) (c : Nat → Bool) : Prop where
  possible : ∀ p, HasRed c p → s.candidates.testBit (stride*p) = true
  reflect : ∀ i, s.reflected.testBit i = true →
    ∃ p, HasRed c p ∧ i = stride*(board-1-p)
  double : ∀ i, s.doubled.testBit i = true → ∃ p, HasRed c p ∧ i = stride*(2*p)
  even : ∀ i, s.evenHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=0 ∧ i = stride*(p/2)
  odd : ∀ i, s.oddHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=1 ∧ i = stride*(p/2)

private lemma avoid_correct {s : State} {c : Nat → Bool} {p q : Nat}
    (valid : Compatible s c) (h : NoRedTriples c)
    (hp : HasRed c p) (hq : HasRed c q) (hne : p ≠ q) :
    (avoid s p).testBit (stride*q) = false := by
  apply Bool.eq_false_iff.mpr
  intro hbad
  simp only [avoid, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbad
  rcases hbad with (⟨hbound, hmark⟩ | hmark) | ⟨hbound, hmark⟩
  · obtain ⟨r, hr, hidx⟩ := valid.reflect _ hmark
    have hrlt := hr.1
    simp only [board, stride] at hidx hbound hrlt
    exact no_red_middle h hq hr hp (by omega) (by intro he; omega)
  · obtain ⟨r, hr, hidx⟩ := valid.double _ hmark
    simp only [stride] at hidx
    exact no_red_middle h hp hq hr (by omega) hne
  · split at hmark
    · rename_i hpEven
      obtain ⟨r, hr, hrEven, hidx⟩ := valid.even _ hmark
      simp only [stride] at hidx hbound
      exact no_red_middle h hp hr hq (by omega) (by intro he; omega)
    · rename_i hpOdd
      obtain ⟨r, hr, hrOdd, hidx⟩ := valid.odd _ hmark
      simp only [stride] at hidx hbound
      exact no_red_middle h hp hr hq (by omega) (by intro he; omega)

private lemma erase_compatible {s : State} {c : Nat → Bool} {p : Nat}
    (valid : Compatible s c) (hp : ¬ HasRed c p) : Compatible (erase s p) c := by
  refine ⟨?_, valid.reflect, valid.double, valid.even, valid.odd⟩
  intro q hq
  have hne : p ≠ q := by intro he; exact hp (he ▸ hq)
  have hd : stride*p ≠ stride*q := by simp [stride]; exact hne
  simp [erase, Nat.testBit_xor, pointBit, valid.possible _ hq, hd]

private lemma choose_compatible {s : State} {c : Nat → Bool} {p : Nat}
    (valid : Compatible s c) (h : NoRedTriples c) (hp : HasRed c p) :
    Compatible (choose s p) c := by
  constructor
  · intro q hq
    by_cases he : p = q
    · simp [choose, he, pointBit]
    · simp [choose, Nat.testBit_xor, avoid_correct valid h hp hq he, valid.possible _ hq]
  · intro i hi
    simp only [choose, Nat.testBit_or, pointBit, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact hi.elim (valid.reflect i) (fun he => ⟨p, hp, he.symm⟩)
  · intro i hi
    simp only [choose, Nat.testBit_or, pointBit, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact hi.elim (valid.double i) (fun he => ⟨p, hp, he.symm⟩)
  · intro i hi
    dsimp [choose] at hi
    split at hi
    · rename_i he
      simp only [Nat.testBit_or, Bool.or_eq_true, pointBit, decide_eq_true_eq] at hi
      exact hi.elim (valid.even i) (fun hi' => ⟨p, hp, he, hi'.symm⟩)
    · exact valid.even i hi
  · intro i hi
    dsimp [choose] at hi
    split at hi
    · rename_i he
      simp only [Nat.testBit_or, Bool.or_eq_true, pointBit, decide_eq_true_eq] at hi
      exact hi.elim (valid.odd i) (fun hi' => ⟨p, hp, he, hi'.symm⟩)
    · exact valid.odd i hi

private def Closed (s : State) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → Compatible s c → False

private def Forces (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b

theorem force112 (c : Nat → Bool)
    (hAnchor : c 108 = true) (hRed : c 112 = true) (hEnd : c 217 = true)
    (hBlue : ∀ p : Nat, 108 < p → p < 112 → c p = false)
    (closed : NoRedTriples c → NoBlueRuns c → Compatible initial c → False) : Forces c := by
  by_contra no
  have red : NoRedTriples c := by
    intro a d hd hb hm
    apply no
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    have ht' : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by simp at ht; omega
    rcases ht' with he | he | he
    · simpa [he] using hm.1
    · simpa [he] using hm.2.1
    · simpa [he] using hm.2.2
  have blue : NoBlueRuns c := by
    intro a d hd hb
    by_contra! h
    apply no
    refine ⟨false, a, d, hd, hb, ?_⟩
    intro t _
    exact Bool.eq_false_iff.mpr (h t)
  have blank : Compatible ⟨blankMask, 0,0,0,0,0⟩ c := by
    constructor
    · intro q hq
      have out : q ≤ 108 ∨ 112 ≤ q := by
        by_contra! inside
        exact Bool.false_ne_true ((hBlue q inside.1 inside.2).symm.trans hq.2)
      have checked : ∀ t : Fin board, t.val ≤ 108 ∨ 112 ≤ t.val →
          blankMask.testBit (stride*t.val) = true := by decide +kernel
      exact checked ⟨q,hq.1⟩ out
    all_goals simp
  have h108 : HasRed c 108 := ⟨by decide, hAnchor⟩
  have h112 : HasRed c 112 := ⟨by decide, hRed⟩
  have h217 : HasRed c 217 := ⟨by decide, hEnd⟩
  exact closed red blue
    (choose_compatible (choose_compatible (choose_compatible blank red h108) red h112) red h217)

theorem endpointCase (finiteObstruction : Closed initial) : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r h108 h112 hgap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i, e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]; simp [h]
  have gap : ∀ q, 108 < q → q < 112 → ext q = false := by
    intro q h1 h2
    have := hgap ⟨q, by omega⟩ h1 h2
    rw [hext]; simpa [show q < 217 by omega] using this
  have e108 : ext 108 = true := by rw [hext]; simpa using h108
  have e112 : ext 112 = true := by rw [hext]; simpa using h112
  have e217 : ext 217 = true := by rw [hext]; simp
  have forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → ext (a + t.val * d) = b := by
    exact force112 ext e108 e112 e217 gap (finiteObstruction ext)
  obtain ⟨b, a, d, hd, hb, hall⟩ := forces
  cases b
  · -- a blue progression of length fifteen
    simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by change a + 14 * d = 217; omega, e217] at h14
      exact Bool.noConfusion h14
  · -- a red progression of length three
    simp only [if_true] at hb hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    change ext (a + 0 * d) = true at h0
    change ext (a + 1 * d) = true at h1
    change ext (a + 2 * d) = true at h2
    by_cases hlt : a + 2 * d < 217
    · apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (a + 0 * d)) = true
        rw [hc _ (by omega)]; exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]; exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]; exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]; exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]; exact h1


-- Independently written spelling of the catalog endpoint. Definitional equality checks every bound.
private def ExpectedGap112 : Prop :=
  ∀ color : Fin 217 → Bool,
    color 108 = true →
    color (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → color i = false) →
    (∀ first step : Fin 217, 0 < step.val → first.val + 2 * step.val < 217 →
      ¬ (∀ j : Fin 3, color (Fin.ofNat 217 (first.val + j.val * step.val)) = true)) →
    (∀ first step : Fin 217, 0 < step.val → first.val + 14 * step.val < 217 →
      ¬ (∀ j : Fin 15, color (Fin.ofNat 217 (first.val + j.val * step.val)) = false)) →
    ∃ step : Fin 109, 0 < step.val ∧ ∀ j : Fin 2,
      color (Fin.ofNat 217 (217 - (2 - j.val) * step.val)) = true

private theorem guardMatches :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 = ExpectedGap112 := rfl

private theorem guardedEndpoint (certificate : Closed initial) : ExpectedGap112 :=
  endpointCase certificate

#print axioms OMA.W315Gap112.force112
#print axioms OMA.W315Gap112.endpointCase
#print axioms OMA.W315Gap112.guardMatches
#print axioms OMA.W315Gap112.guardedEndpoint

end OMA.W315Gap112
