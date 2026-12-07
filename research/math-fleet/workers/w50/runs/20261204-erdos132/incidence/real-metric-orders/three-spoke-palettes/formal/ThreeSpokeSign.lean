import ThreeSpokePolynomial

namespace Erdos132.ThreeSpokePolynomial

def anyPositive (p : Tape) : Bool := p.any (fun c => decide (0<c))
def allNonnegative (p : Tape) : Bool := p.all (fun c => decide (0≤c))
def positiveTape (p : Tape) : Bool := allNonnegative p && anyPositive p

theorem value_nonnegative (p : Tape) {t : ℝ} (ht : 0≤t)
    (h : ∀c∈p,0≤c) : 0≤value t p := by
  induction p with
  | nil => simp [value]
  | cons a as ih =>
    have ha : (0:ℝ)≤a := by exact_mod_cast h a List.mem_cons_self
    have hs := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact add_nonneg ha (mul_nonneg ht hs)

theorem value_positive (p : Tape) {t : ℝ} (ht : 0<t)
    (h : ∀c∈p,0≤c) (w : ∃c∈p,0<c) : 0<value t p := by
  induction p with
  | nil => simpa using w
  | cons a as ih =>
    have htail : ∀c∈as,0≤c := fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨c,mem,pos⟩ := w
    rcases List.mem_cons.mp mem with rfl|m
    · have ha : (0:ℝ)<a := by exact_mod_cast pos
      exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht.le (value_nonnegative as ht.le htail))
    · have ha : (0:ℝ)≤a := by exact_mod_cast h a List.mem_cons_self
      exact add_pos_of_nonneg_of_pos ha (mul_pos ht (ih htail ⟨c,m,pos⟩))

theorem positiveTape_sound (p : Tape) {t : ℝ} (ht : 0<t) (ok : positiveTape p=true) :
    0<value t p := by
  obtain ⟨hn,hw⟩ := Bool.and_eq_true.mp ok
  obtain ⟨c,hc,pos⟩ := List.any_eq_true.mp hw
  exact value_positive p ht (fun b hb => of_decide_eq_true (List.all_eq_true.mp hn b hb))
    ⟨c,hc,of_decide_eq_true pos⟩

def excludesAboveOne (p : Tape) : Bool :=
  positiveTape (atOne p) || positiveTape (smul (-1) (atOne p))

theorem excludesAboveOne_sound {t : ℝ} (ht : 1<t) (p : Tape)
    (ok : excludesAboveOne p=true) : value t p≠0 := by
  intro h
  have tpos : 0<t-1 := by linarith
  have q : value (t-1) (atOne p)=0 := by rw [value_atOne,show 1+(t-1)=t by ring,h]
  rcases Bool.or_eq_true.mp ok with yes|yes
  · exact (positiveTape_sound _ tpos yes).ne' q
  · have bad := positiveTape_sound _ tpos yes
    rw [value_smul,q,mul_zero] at bad
    exact (lt_irrefl _ bad)

/-- A fraction-free identity of the coefficient lists certifies that all
zeros of p are zeros of q. The explicit integer multiplier only needs
to be nonzero on the q side. -/
def proportional (p q : Tape) : Bool :=
  let a := (strip p).getLast?.getD 0
  let b := (strip q).getLast?.getD 0
  decide (a≠0) && decide (strip (smul b p)=strip (smul a q))

theorem proportional_sound (p q : Tape) {t : ℝ} (ok : proportional p q=true)
    (zero : value t p=0) : value t q=0 := by
  let a := (strip p).getLast?.getD 0
  let b := (strip q).getLast?.getD 0
  obtain ⟨ha,eq⟩ := Bool.and_eq_true.mp ok
  have an : a≠0 := of_decide_eq_true ha
  have ar : (a:ℝ)≠0 := by exact_mod_cast an
  have ident : strip (smul b p)=strip (smul a q) := of_decide_eq_true eq
  have zv := congrArg (value t) ident
  simp only [value_strip,value_smul,zero,mul_zero] at zv
  exact (mul_eq_zero.mp zv.symm).resolve_left ar

theorem split_sound (p g h : Tape) {t : ℝ}
    (ok : proportional p (mul g h)=true) (zero : value t p=0) :
    value t g=0 ∨ value t h=0 := by
  have test := proportional_sound _ _ ok zero
  rwa [value_mul,mul_eq_zero] at test

#print axioms excludesAboveOne_sound
#print axioms proportional_sound
#print axioms split_sound
end Erdos132.ThreeSpokePolynomial
