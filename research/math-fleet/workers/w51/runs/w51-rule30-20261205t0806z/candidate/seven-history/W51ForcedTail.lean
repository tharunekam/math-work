import W51ForcedHalf

/-! A finitely supported western half under a periodic driver containing
black can never repeat a complete row at the driver's phase. Comparing
two phase-aligned rows gives a quantitative boundary defect without an
eastern half or a singleton initial condition. This extends the
two-column comparison in Hee-San's R2 reduction to its abstract system. -/
namespace W51.ForcedTail
open W51.ForcedHalf

theorem finite_at {w X} (ex : Evolves w X) (K : Nat)
    (finite : ∀ j, K≤j → X 0 j=false) (t j : Nat) (beyond : K+t≤j) : X t j=false := by
  induction t generalizing j with
  | zero => exact finite j beyond
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [ex.2 t j,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rfl

private theorem shift {w X} (ex : Evolves w X) (a : Nat) (v : Nat → Bool)
    (phase : ∀ t, w (a+t)=v t) : Evolves v (fun t => X (a+t)) := by
  constructor
  · intro t
    change X (a+(t+1)) 0=xor (X (a+t) 1) (X (a+t) 0 || v t)
    rw [show a+(t+1)=a+t+1 by omega,ex.1,phase]
  · intro t j
    exact ex.2 (a+t) j

private theorem determined {w X Y} (ex : Evolves w X) (ey : Evolves w Y)
    (eq : ∀ j, X 0 j=Y 0 j) (t j : Nat) : X t j=Y t j := by
  induction t generalizing j with
  | zero => exact eq j
  | succ t ih =>
    cases j with
    | zero => rw [ex.1,ey.1,ih 0,ih 1]
    | succ j => rw [ex.2,ey.2,ih j,ih (j+1),ih (j+2)]

private theorem fixed_west {w X} (ex : Evolves w X) (b : Nat)
    (empty : ∀ t j, b≤j → X t j=false) : ∀ t j, X t j=false := by
  induction b with
  | zero => exact fun t j => empty t j (Nat.zero_le _)
  | succ b ih =>
    apply ih
    intro t j hj
    by_cases high : b+1≤j
    · exact empty t j high
    · have eq : j=b := by omega
      subst j
      have update := ex.2 t b
      rw [empty (t+1) (b+1) (by omega),empty t (b+2) (by omega),
        empty t (b+1) (by omega)] at update
      cases e : X t b with
      | false => rfl
      | true => rw [e] at update; exact Bool.noConfusion update

/-- A black phase precludes a return to the complete initial western row. -/
theorem rows_differ {w X} (ex : Evolves w X) (K p : Nat)
    (finite : ∀ j, K≤j → X 0 j=false) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) :
    ∃ j, j<K+p ∧ X 0 j≠X p j := by
  classical
  apply Classical.byContradiction
  intro no
  have eq (j : Nat) : X 0 j=X p j := by
    by_cases small : j<K+p
    · exact Classical.byContradiction (fun bad => no ⟨j,small,bad⟩)
    · rw [finite j (by omega),finite_at ex K finite p j (by omega)]
  have shifted : Evolves w (fun t => X (p+t)) :=
    shift ex p w (fun t => by rw [Nat.add_comm p t,period])
  have row_period (t j : Nat) : X (t+p) j=X t j := by
    have d := determined ex shifted (fun i => by simpa only [Nat.add_zero] using eq i) t j
    simpa only [Nat.add_comm p t] using d.symm
  have empty (t j : Nat) (hj : K+p≤j) : X t j=false := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t<p
      · exact finite_at ex K finite t j (by omega)
      · have less : t-p<t := by omega
        have back := row_period (t-p) j
        rw [show t-p+p=t by omega] at back
        exact back.trans (ih (t-p) less)
  have blank := fixed_west ex (K+p) empty
  obtain ⟨t,on⟩ := black
  have x := ex.1 t
  rw [blank (t+1) 0,blank t 1,blank t 0,on] at x
  exact Bool.noConfusion x

private theorem black_after {w : Nat → Bool} {p : Nat} (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (T : Nat) :
    ∃ i, w (T+i)=true := by
  obtain ⟨a,atBlack⟩ := black
  have many (m : Nat) : w (a+m*p)=w a := by
    induction m with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]
    | succ m ih => simpa only [Nat.succ_mul,←Nat.add_assoc,period] using ih
  have wide : T≤T*p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left T pos
  have later : T+(a+T*p-T)=a+T*p := by omega
  exact ⟨a+T*p-T,by rw [later,many,atBlack]⟩

/-- Every pair of driver-phase windows starting at T and T+p has a
western boundary disagreement strictly before K+T+p relative ticks. -/
theorem first_phase_defect {w X} (ex : Evolves w X) (K p : Nat)
    (finite : ∀ j, K≤j → X 0 j=false) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (T : Nat) :
    ∃ d, d<K+T+p ∧ First (X T) (X (T+p)) d ∧
      (∀ i, i<d → X (T+i) 0=X (T+i+p) 0) ∧ X (T+d) 0≠X (T+d+p) 0 := by
  let v (t : Nat) := w (T+t)
  let A (t : Nat) := X (T+t)
  let B (t : Nat) := X ((T+p)+t)
  have ea : Evolves v A := shift ex T v (fun _ => rfl)
  have eb : Evolves v B := shift ex (T+p) v (fun t => by
    change w ((T+p)+t)=w (T+t)
    rw [show (T+p)+t=(T+t)+p by omega,period])
  have per (t : Nat) : v (t+p)=v t := by
    change w (T+(t+p))=w (T+t)
    rw [←Nat.add_assoc,period]
  obtain ⟨j,hj,ne⟩ := rows_differ ea (K+T) p (fun j hj => finite_at ex K finite T j hj)
    pos per (black_after pos period black T)
  have mismatch : A 0 j≠B 0 j := ne
  obtain ⟨d,small,first⟩ := first_of_mismatch (A 0) (B 0) j mismatch
  obtain ⟨before,seen⟩ := first_observation ea eb d 0 first
  change X (T+(0+d)) 0≠X ((T+p)+(0+d)) 0 at seen
  rw [Nat.zero_add,show (T+p)+d=T+d+p by omega] at seen
  refine ⟨d,by omega,first,?_,seen⟩
  intro i hi
  have e := before i hi
  change X (T+(0+i)) 0=X ((T+p)+(0+i)) 0 at e
  rwa [Nat.zero_add,show (T+p)+i=T+i+p by omega] at e

private theorem equal_or_witness {a b c : Bool} (different : a≠b) : a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The discrepant tick either occurs at a white phase or supplies an
actual R2 witness on one of the two aligned windows. -/
theorem masked_alternative {w X} (ex : Evolves w X) (K p : Nat)
    (finite : ∀ j, K≤j → X 0 j=false) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (T : Nat) :
    (∃ t, T≤t ∧ t<T+(K+T+p)+p ∧ w t=true ∧ X t 0=w (t+1)) ∨
    ∃ d, d<K+T+p ∧ w (T+d)=false ∧ X (T+d) 0≠X (T+d+p) 0 := by
  obtain ⟨d,hd,_,_,ne⟩ := first_phase_defect ex K p finite pos period black T
  cases hb : w (T+d) with
  | false => exact Or.inr ⟨d,hd,hb,ne⟩
  | true =>
    left
    rcases equal_or_witness (c:=w (T+d+1)) ne with first | second
    · exact ⟨T+d,by omega,by omega,hb,first⟩
    · refine ⟨T+d+p,by omega,by omega,(period _).trans hb,?_⟩
      rw [show T+d+p+1=(T+d+1)+p by omega,period]
      exact second

#print axioms finite_at
#print axioms rows_differ
#print axioms first_phase_defect
#print axioms masked_alternative
end W51.ForcedTail
