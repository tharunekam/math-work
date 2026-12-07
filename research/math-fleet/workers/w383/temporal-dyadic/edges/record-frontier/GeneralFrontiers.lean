prelude
import FrontierDebt

namespace Rule30GeneralFrontiers

/-- Right-moving Rule 30 coordinates. The initial choices at all positive offsets are free. -/
structure Dynamics (R : Nat → Nat → Bool) : Prop where
  edge : ∀t,R 0 t=true
  first : ∀t,R 1 (t+1)= !R 1 t
  tick : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t))

/-- Rowland's record a(r) is specified by its first differing coordinate at time 2^r. -/
structure Records (R : Nat → Nat → Bool) (a : Nat → Nat) : Prop where
  differs : ∀r,R (a r) (2^r)≠R (a r) 0
  before : ∀r i,i<a r → R i (2^r)=R i 0

private theorem gate (a b c : Bool) : ((a ^^ c)=(b ^^ c)) ↔ a=b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem one_step {R} (rule : Dynamics R) (k t u : Nat)
    (low : ∀i,i<k → R i t=R i u) :
    (R k (t+1)=R k (u+1)) ↔ R k t=R k u := by
  cases k with
  | zero => simp only [rule.edge]
  | succ k =>
    cases k with
    | zero => rw [rule.first,rule.first]; simp
    | succ j => rw [rule.tick,rule.tick,low (j+1) (by omega),low j (by omega),gate]

private theorem timing {R a} (rule : Dynamics R) (h : Records R a) (r t : Nat) :
    ∀k,k≤a r → ((R k (2^r+t)=R k t) ↔ (R k (2^r)=R k 0)) := by
  induction t with
  | zero => intro k hk; simp
  | succ t ih =>
    intro k hk
    have z:=one_step rule k (2^r+t) t (fun i hi=>(ih i (by omega)).2 (h.before r i (by omega)))
    simpa only [Nat.add_succ] using z.trans (ih k hk)

private theorem anti {R a} (rule : Dynamics R) (h : Records R a) (r t : Nat) :
    R (a r) (t+2^r)= !R (a r) t := by
  have d : R (a r) (t+2^r)≠R (a r) t := by
    intro eq
    have z:=timing rule h r t (a r) (Nat.le_refl _)
    rw [Nat.add_comm (2^r) t] at z
    exact h.differs r (z.1 eq)
  cases u:R (a r) (t+2^r) <;> cases v:R (a r) t <;> simp_all

private theorem increasing {R a} (rule : Dynamics R) (h : Records R a) (r : Nat) :
    a r<a (r+1) := by
  apply Classical.byContradiction
  intro bad
  let j:=a (r+1)
  have per (t : Nat) : R j (t+2^(r+1))=R j t := by
    rw [Nat.pow_succ,show t+2^r*2=t+2^r+2^r by omega]
    by_cases same : j=a r
    · rw [same,anti rule h,anti rule h,Bool.not_not]
    · have low : j<a r:=by dsimp [j] at *; omega
      have prev (u : Nat) : R j (u+2^r)=R j u:=by
        rw [Nat.add_comm u (2^r)]
        exact (timing rule h r u j (by omega)).2 (h.before r j low)
      rw [prev,prev]
  have z:=per 0
  rw [Nat.zero_add] at z
  exact h.differs (r+1) z

private theorem after_unit {R a} (rule : Dynamics R) (h : Records R a) (r : Nat)
    (unit : a (r+1)=a r+1) (u : Nat) (less : u<2^r) : a (r+1)+2*u≤a (r+1+u) := by
  let b:=a r
  have h0:=anti rule h r
  have h1 : ∀t,R (b+1) (t+2^(r+1))= !R (b+1) t:=by
    rw [←unit]
    exact anti rule h (r+1)
  induction u with
  | zero => simp
  | succ u ih =>
    have prior:=ih (by omega)
    have grows:=increasing rule h (r+1+u)
    have pair:=Rule30Restart.anchored R rule.tick b r h0 h1 (u+1) less
    let e:=r+1+(u+1)
    have pos:=Nat.two_pow_pos e
    have cap:2^e-(2^r-(u+1))<2^e:=by omega
    have per:=Rule30NewtonOrbit.periodic_of_span pair.1 (r:=e) cap 0
    have missing : a e≠b+2*(u+1) := by
      intro eq
      have z:=anti rule h e 0
      rw [eq,per] at z
      have no (w : Bool) : w≠ !w := by cases w <;> decide
      exact no _ z
    change a (r+1)+2*(u+1)≤a e
    have fresh : a (r+1+u)<a e:=grows
    have init : a (r+1)=b+1:=unit
    omega

def threshold : Nat → Nat
  | 0 => 2
  | n+1 => threshold n+2^(threshold n-1)

private theorem size (n : Nat) : 2+n≤threshold n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p:=Nat.two_pow_pos (threshold n-1)
    rw [threshold]
    omega

/-- Simultaneously for every initial row with defined dyadic first records, the
pointwise minimum is bounded below by 2s−n throughout the n-th exponential threshold. -/
theorem universal (R : Nat → Nat → Bool) (rule : Dynamics R) (a : Nat → Nat)
    (h : Records R a) (n s : Nat) (lo : 1≤s) (hi : s<threshold n) :
    2*s≤a s+n := by
  induction n generalizing s with
  | zero =>
    change s<2 at hi
    have eq:s=1:=by omega
    have pos : 0<a 0 := by
      by_cases zero : a 0=0
      · have fail:=h.differs 0
        rw [zero,rule.edge,rule.edge] at fail
        exact False.elim (fail rfl)
      · omega
    have inc:=increasing rule h 0
    rw [eq]
    omega
  | succ n ih =>
    exact Rule30FrontierDebt.extend a (increasing rule h) (after_unit rule h)
      1 (threshold n) 0 n (by have z:=size n; omega)
      (fun k l hk=>by simpa using ih k l hk) s lo hi

end Rule30GeneralFrontiers
#print axioms Rule30GeneralFrontiers.universal
