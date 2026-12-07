prelude
import GeneralFrontiers

namespace Rule30ArbitraryReturn
open Rule30GeneralFrontiers (Dynamics Records threshold universal)

private theorem least {D : Nat → Prop} (k : Nat) (hit : D k) :
    ∃j,D j ∧ ∀i,i<j → ¬D i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃i,i<k ∧ D i
    · obtain ⟨i,lt,h⟩:=earlier
      exact ih i lt h
    · exact ⟨k,hit,fun i lt h=>earlier ⟨i,lt,h⟩⟩

private theorem exterior {R} (rule : Dynamics R) (M : Nat)
    (last : R M 0=true) (rest : ∀j,M<j → R j 0=false) (t : Nat) :
    R (M+2*t) t=true ∧ ∀j,M+2*t<j → R j t=false := by
  induction t with
  | zero => simpa using And.intro last rest
  | succ t ih =>
    constructor
    · rw [show M+2*(t+1)=M+2*t+2 by omega,rule.tick,ih.2 _ (by omega),ih.2 _ (by omega),ih.1]
      rfl
    · intro j hj
      have e:j-2+2=j:=by omega
      rw [←e,rule.tick,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

private theorem finite_has_records {R} (rule : Dynamics R) (M : Nat)
    (last : R M 0=true) (rest : ∀j,M<j → R j 0=false) :
    ∃a, Records R a := by
  classical
  have each (r : Nat) : ∃j,R j (2^r)≠R j 0 ∧ ∀i,i<j → R i (2^r)=R i 0 := by
    let D (i : Nat):=R i (2^r)≠R i 0
    have d:D (M+2*2^r) := by
      dsimp [D]
      rw [(exterior rule M last rest (2^r)).1,rest _ (by have h:=Nat.two_pow_pos r; omega)]
      decide
    obtain ⟨j,h,low⟩:=least (D:=D) _ d
    exact ⟨j,h,fun i hi=>Classical.byContradiction (low i hi)⟩
  let a (r : Nat):=Classical.choose (each r)
  exact ⟨a,⟨fun r=>(Classical.choose_spec (each r)).1,
    fun r=>(Classical.choose_spec (each r)).2⟩⟩

def tick (v : Nat → Bool) : Nat → Bool
  | 0 => true
  | 1 => !v 1
  | j+2 => v (j+2) ^^ (v (j+1) || v j)

def evolve (v : Nat → Bool) : Nat → Nat → Bool
  | 0 => v
  | t+1 => tick (evolve v t)

private theorem completes (R : Nat → Nat → Bool) (rule : Dynamics R) (J : Nat) :
    ∃Y : Nat → Nat → Bool, ∃a, Dynamics Y ∧ Records Y a ∧ ∀t j,j≤J → Y j t=R j t := by
  let v (i : Nat):=if i≤J then R i 0 else decide (i=J+1)
  let Y (i t : Nat):=evolve v t i
  have laws : Dynamics Y := by
    constructor
    · intro t
      cases t with
      | zero => simpa [Y,evolve,v] using rule.edge 0
      | succ t => rfl
    · intro t; rfl
    · intro j t; rfl
  have last : Y (J+1) 0=true:=by simp [Y,evolve,v]
  have rest (i : Nat) (hi:J+1<i) : Y i 0=false := by
    simp [Y,evolve,v,show ¬i≤J by omega,show i≠J+1 by omega]
  obtain ⟨a,ha⟩:=finite_has_records laws (J+1) last rest
  refine ⟨Y,a,laws,ha,?_⟩
  intro t
  induction t with
  | zero => intro j hj; simp [Y,evolve,v,hj]
  | succ t ih =>
    intro j hj
    cases j with
    | zero => rw [laws.edge,rule.edge]
    | succ j =>
      cases j with
      | zero => rw [laws.first,rule.first,ih 1 hj]
      | succ j =>
        rw [laws.tick,rule.tick,ih (j+2) hj,ih (j+1) (by omega),ih j (by omega)]

/-- Any lower estimate on all defined records transfers to arbitrary infinite
initial interiors, at every starting time, by finite extension of the tested prefix. -/
theorem transfer (s j : Nat) (bound : ∀(Y : Nat → Nat → Bool), Dynamics Y →
    ∀a : Nat → Nat, Records Y a → j<a s)
    (R : Nat → Nat → Bool) (rule : Dynamics R) (t : Nat) : R j (t+2^s)=R j t := by
  let S (k u : Nat):=R k (t+u)
  have lawS : Dynamics S := by
    constructor
    · intro u; exact rule.edge _
    · intro u; exact rule.first (t+u)
    · intro k u; exact rule.tick k (t+u)
  obtain ⟨Y,a,lawY,rec,agree⟩:=completes S lawS j
  have ret:=rec.before s j (bound Y lawY a rec)
  rw [agree _ _ (Nat.le_refl j),agree _ _ (Nat.le_refl j)] at ret
  simpa [S] using ret

/-- Every normalized right-moving Rule 30 row, including an arbitrary infinite
interior, has this returning spatial prefix at every initial time. -/
theorem universal_prefix (R : Nat → Nat → Bool) (rule : Dynamics R)
    (n s j t : Nat) (lo : 1≤s) (hi : s<threshold n) (early : j+n<2*s) :
    R j (t+2^s)=R j t := by
  apply transfer s j _ R rule t
  intro Y h a rec
  have estimate:=universal Y h a rec n s lo hi
  omega

end Rule30ArbitraryReturn
#print axioms Rule30ArbitraryReturn.transfer
#print axioms Rule30ArbitraryReturn.universal_prefix
