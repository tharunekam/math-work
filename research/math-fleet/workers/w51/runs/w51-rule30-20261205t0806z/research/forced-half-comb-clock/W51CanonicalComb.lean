import W51Rule30Line

/-! Hee-San's R2.H2 forced half, with western depth zero immediately left of the wall.
The wall is black at odd times. The seven-cell, four-phase ether comes from
WolframInstitute/Rule30PrizeKit. Compare Rule30TruncatedEtherFront for the
moving-front method, and Rule30ZeroBoundaryBarriers for unbounded survivals. -/
namespace W51.CanonicalComb
open W51.Rule30Line

def clock (t : Nat) : Bool := decide (t%2=1)

def Law (u : Nat → Nat → Bool) : Prop :=
  (∀ t, u (t+1) 0 = rule (u t 1) (u t 0) (clock t)) ∧
  ∀ t j, u (t+1) (j+1) = rule (u t (j+2)) (u t (j+1)) (u t j)

def Hit (u : Nat → Nat → Bool) (t : Nat) : Prop :=
  clock t = true ∧ u t 0 = clock (t+1)

def FirstHit (u : Nat → Nat → Bool) (t : Nat) : Prop :=
  Hit u t ∧ ∀ k < t, ¬ Hit u k

def model (t : Nat) (j : Int) : Bool := ether t (-j-1)

def extend (u : Nat → Nat → Bool) (t : Nat) (j : Int) : Bool :=
  if j<0 then model t j else u t j.toNat

theorem extend_nat (u : Nat → Nat → Bool) (t j : Nat) : extend u t j = u t j := by
  simp [extend]

theorem extend_rule (u : Nat → Nat → Bool) (law : Law u) (t : Nat) (z : Int) (hz : 0≤z) :
    extend u (t+1) z = rule (extend u t (z+1)) (extend u t z) (extend u t (z-1)) := by
  by_cases origin : z=0
  · subst z
    have edge : extend u t (-1) = clock t := ether_center t
    rw [edge]
    exact law.1 t
  · let n := z.toNat-1
    have a : z.toNat=n+1 := by dsimp [n]; omega
    have l : (z+1).toNat=n+2 := by dsimp [n]; omega
    have r : (z-1).toNat=n := by dsimp [n]; omega
    simpa only [extend, if_neg (show ¬z<0 by omega), if_neg (show ¬z+1<0 by omega),
      if_neg (show ¬z-1<0 by omega), a, l, r] using law.2 t n

theorem model_rule (t : Nat) (z : Int) :
    model (t+1) z = rule (model t (z+1)) (model t z) (model t (z-1)) := by
  simpa only [model, show -(z+1)-1=(-z-1)-1 by omega, show -(z-1)-1=(-z-1)+1 by omega] using
    ether_rule t (-z-1)

theorem model_safe (t : Nat) : ¬ (clock t=true ∧ model t 0=clock (t+1)) := by
  intro ⟨black, predicted⟩
  have e := ether_rule t 0
  change ether (t+1) 0 = rule (model t 0) (ether t 0) (ether t 1) at e
  have cur : ether t 0=true := (ether_center t).trans black
  have next : ether (t+1) 0=clock (t+1) := ether_center (t+1)
  rw [cur, predicted, next] at e
  cases s : clock (t+1) <;> simp [s,rule] at e

/-- Initial agreement below a cut gives agreement throughout its unvisited triangle. -/
theorem before (u : Nat → Nat → Bool) (law : Law u) (D : Nat)
    (agree : ∀ j < D, u 0 j=model 0 j) (t : Nat) (z : Int) (lt : z+(t:Int)<D) :
    extend u t z=model t z := by
  induction t generalizing z with
  | zero =>
    by_cases neg : z<0
    · exact if_pos neg
    · rw [extend, if_neg neg]
      have h := agree z.toNat (by omega)
      simpa only [show (z.toNat:Int)=z by omega] using h
  | succ t ih =>
    by_cases neg : z<0
    · exact if_pos neg
    · rw [extend_rule u law t z (by omega), model_rule, ih (z+1) (by omega),
        ih z (by omega), ih (z-1) (by omega)]

/-- Rule 30 permutes its westernmost input. A disagreement at the end
of the matching prefix is observable at the head exactly at that depth. -/
theorem on_front (u : Nat → Nat → Bool) (law : Law u) (D : Nat)
    (agree : ∀ j < D, u 0 j=model 0 j) (diff : u 0 D ≠ model 0 D)
    (t : Nat) (le : t≤D) : extend u t ((D:Int)-t) ≠ model t ((D:Int)-t) := by
  induction t with
  | zero => simpa only [Int.natCast_zero,Int.sub_zero,extend_nat] using diff
  | succ t ih =>
    let z : Int := (D:Int)-(t+1:Nat)
    change extend u (t+1) z ≠ model (t+1) z
    rw [extend_rule u law t z (by dsimp [z]; omega), model_rule,
      before u law D agree t z (by dsimp [z]; omega),
      before u law D agree t (z-1) (by dsimp [z]; omega)]
    have q : z+1=(D:Int)-t := by dsimp [z]; omega
    rw [q]
    have h := ih (by omega)
    generalize extend u t ((D:Int)-t) = a at h ⊢
    generalize model t ((D:Int)-t) = b at h ⊢
    generalize model t z = c
    generalize model t (z-1) = d
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]

theorem no_hit_before (u : Nat → Nat → Bool) (law : Law u) (D : Nat)
    (agree : ∀ j < D, u 0 j=model 0 j) (t : Nat) (lt : t<D) : ¬ Hit u t := by
  rintro ⟨wall, read⟩
  have same : u t 0 = model t 0 := by
    exact (extend_nat u t 0).symm.trans (before u law D agree t 0 (by omega))
  exact model_safe t ⟨wall,same.symm.trans read⟩

theorem odd_first (u : Nat → Nat → Bool) (law : Law u) (D : Nat)
    (agree : ∀ j < D, u 0 j=model 0 j) (diff : u 0 D ≠ model 0 D)
    (odd : D%2=1) : FirstHit u D := by
  have black : clock D = true := decide_eq_true odd
  have ne : u D 0 ≠ model D 0 := by
    have b := on_front u law D agree diff D (Nat.le_refl D)
    rw [Int.sub_self] at b
    exact fun eq => b ((extend_nat u D 0).trans eq)
  have safe : model D 0 ≠ clock (D+1) := fun eq => model_safe D ⟨black,eq⟩
  have eq : u D 0=clock (D+1) := by
    cases a : u D 0 <;> cases b : model D 0 <;> cases e : clock (D+1) <;> simp_all
  exact ⟨⟨black,eq⟩,no_hit_before u law D agree⟩

def seed (q j : Nat) : Bool := decide (j<7*q ∧ j%7=0)

theorem model_initial (j : Nat) : model 0 j = decide (j%7=0) := by
  have idx : -(j:Int)-1 = -((j+1:Nat):Int) := by omega
  rw [model,idx,ether_west]
  by_cases h : j%7=0
  · simp only [decide_eq_true h,decide_eq_true (show (j+1)%7=1 by omega)]
  · simp only [decide_eq_false h,decide_eq_false (show (j+1)%7≠1 by omega)]

theorem seed_prefix (q j : Nat) (h : j<7*q) : seed q j=model 0 j := by
  simp only [seed,model_initial,h,true_and]

theorem odd_spike_count (u : Nat → Nat → Bool) (law : Law u) (q : Nat)
    (init : ∀ j, u 0 j=seed q j) (odd : q%2=1) : FirstHit u (7*q) := by
  apply odd_first u law (7*q)
  · intro j h
    exact (init j).trans (seed_prefix q j h)
  · rw [init,seed,model_initial]
    simp
  · omega

#print axioms before
#print axioms on_front
#print axioms odd_first
#print axioms odd_spike_count
end W51.CanonicalComb
