import W51ForcedTail

/-! Hee-San's R2 separates the forced western half into adjacent and
isolated black drivers. In a putative counterexample the forcing at
the boundary is additive and supported exactly on consecutive black
pairs. For isolated black ticks the forcing vanishes altogether. This
gives an equivalent autonomous white-wall formulation of all of R2.H2. -/
namespace W51.IsolatedDriver
open W51.ForcedHalf

def FiniteRow (X : Nat → Nat → Bool) := ∃ K, ∀ j, K≤j → X 0 j=false

def Witness (w : Nat → Bool) (X : Nat → Nat → Bool) :=
  ∃ t, w t=true ∧ X t 0=w (t+1)

def H2 : Prop := ∀ (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat), 0 < p →
  (∀ t, w (t+p) = w t) → (∃ t, w t = true) → (∀ t, w t = true → w (t+1) = false) →
  (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0 || w t)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∃ t, w t = true ∧ X t 0 = w (t+1)

def WhiteWall : Prop := ∀ (X : Nat → Nat → Bool), FiniteRow X → Evolves (fun _ => false) X →
  ∀ p, 2≤p → ∃ k, X (k*p) 0=false

def Additive (g : Nat → Bool) (X : Nat → Nat → Bool) : Prop :=
  (∀ t, X (t+1) 0=xor (xor (X t 1) (X t 0)) (g t)) ∧
  (∀ t j, X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j))

private theorem local_gate (a b c n : Bool) (no : b=true → c≠n) :
    xor a (c || b)=xor (xor a c) (b && n) := by
  cases a <;> cases b <;> cases c <;> cases n <;> simp_all

theorem adjacent_pair_forcing (w : Nat → Bool) (X : Nat → Nat → Bool) (no : ¬Witness w X) :
    Evolves w X ↔ Additive (fun t => w t && w (t+1)) X := by
  have gate (t : Nat) := local_gate (X t 1) (w t) (X t 0) (w (t+1))
    (fun on eq => no ⟨t,on,eq⟩)
  constructor
  · intro ex
    exact ⟨fun t => (ex.1 t).trans (gate t),ex.2⟩
  · intro ex
    exact ⟨fun t => (ex.1 t).trans (gate t).symm,ex.2⟩

private theorem same_driver {w X} (hits : ∀ t, w t=true → X t 0=true) :
    Evolves w X ↔ Evolves (fun _ => false) X := by
  have forget (t : Nat) : (X t 0 || w t)=(X t 0 || false) := by
    cases on : w t with
    | false => rfl
    | true => rw [hits t on]; rfl
  constructor
  · intro ex
    exact ⟨fun t => by rw [ex.1,forget],ex.2⟩
  · intro ex
    exact ⟨fun t => by rw [forget]; exact ex.1 t,ex.2⟩

def pulse (p t : Nat) := decide (t%p=0)

private theorem pulse_isolated (p : Nat) (two : 2≤p) (t : Nat) (on : pulse p t=true) :
    pulse p (t+1)=false := by
  have zero : t%p=0 := of_decide_eq_true on
  have div := Nat.div_add_mod t p
  have eq : t+1=p*(t/p)+1 := by omega
  unfold pulse
  rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (show 1<p by omega)]
  decide

private theorem clock_iterate {w : Nat → Bool} {p : Nat} (per : ∀ t, w (t+p)=w t)
    (a k : Nat) : w (a+k*p)=w a := by
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

private theorem translate {X : Nat → Nat → Bool} (ex : Evolves (fun _ => false) X)
    (fin : FiniteRow X) (a : Nat) :
    Evolves (fun _ => false) (fun t => X (a+t)) ∧ FiniteRow (fun t => X (a+t)) := by
  obtain ⟨K,small⟩ := fin
  exact ⟨⟨fun t => ex.1 (a+t),fun t j => ex.2 (a+t) j⟩,
    ⟨K+a,fun j hj => W51.ForcedTail.finite_at ex K small a j hj⟩⟩

theorem h2_iff_white_wall : H2 ↔ WhiteWall := by
  constructor
  · intro h2 X finite ex p two
    classical
    apply Classical.byContradiction
    intro no
    have hits (t : Nat) (on : pulse p t=true) : X t 0=true := by
      have zero : t%p=0 := of_decide_eq_true on
      have e := Nat.mod_add_div t p
      have time : (t/p)*p=t := by rw [Nat.mul_comm]; omega
      cases h : X t 0 with
      | false => exact False.elim (no ⟨t/p,by rw [time,h]⟩)
      | true => rfl
    have forced := (same_driver hits).mpr ex
    have periodic (t : Nat) : pulse p (t+p)=pulse p t := by
      simp only [pulse,Nat.add_mod_right]
    have first : pulse p 0=true := by simp [pulse]
    obtain ⟨t,on,equal⟩ := h2 (pulse p) X p (by omega) periodic ⟨0,first⟩
      (pulse_isolated p two) finite forced.1 forced.2
    rw [hits t on,pulse_isolated p two t on] at equal
    contradiction
  · intro wall w X p pos periodic black isolated finite boundary interior
    have ex : Evolves w X := ⟨boundary,interior⟩
    classical
    apply Classical.byContradiction
    intro no
    have hits (t : Nat) (on : w t=true) : X t 0=true := by
      cases h : X t 0 with
      | false => exact False.elim (no ⟨t,on,h.trans (isolated t on).symm⟩)
      | true => rfl
    have zero := (same_driver hits).mp ex
    obtain ⟨a,on⟩ := black
    have two : 2≤p := by
      apply Decidable.by_contra
      intro short
      have one : p=1 := by omega
      have h := periodic a
      rw [one,isolated a on,on] at h
      contradiction
    obtain ⟨path,fin⟩ := translate zero finite a
    obtain ⟨k,off⟩ := wall (fun t => X (a+t)) fin path p two
    have still := (clock_iterate periodic a k).trans on
    have value := hits (a+k*p) still
    change X (a+k*p) 0=false at off
    rw [value] at off
    contradiction

/-- An arbitrary starting time gives the equivalent formulation that
white observations occur arbitrarily far out in each residue class. -/
theorem h2_iff_every_progression : H2 ↔
    ∀ (X : Nat → Nat → Bool), FiniteRow X → Evolves (fun _ => false) X →
      ∀ a p, 2≤p → ∃ k, X (a+k*p) 0=false := by
  rw [h2_iff_white_wall]
  constructor
  · intro wall X fin ex a p hp
    obtain ⟨path,later⟩ := translate ex fin a
    exact wall (fun t => X (a+t)) later path p hp
  · intro all X fin ex p hp
    obtain ⟨k,hit⟩ := all X fin ex 0 p hp
    exact ⟨k,by simpa only [Nat.zero_add] using hit⟩

#print axioms adjacent_pair_forcing
#print axioms h2_iff_white_wall
#print axioms h2_iff_every_progression
end W51.IsolatedDriver
