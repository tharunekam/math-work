import Rule30Gap16Arrival

/-! Exact classification of a finite arrival record once its sixteen-step
onset is identified and its eight-step subperiod is excluded. -/

namespace W51.Gap16Packed.Records

open W51.Gap16Packed.Arrival W51.Gap16Packed.Spacetime

private theorem chain {d e f R : Nat} (h : Prefix d e R) (k : Prefix e f R) :
    Prefix d f R := fun j hj => (h j hj).trans (k j hj)

private theorem swap {d e R : Nat} (h : Prefix d e R) : Prefix e d R :=
  fun j hj => (h j hj).symm

private theorem many {d q R : Nat} (h : Prefix d (d+q) R) (k : Nat) :
    Prefix d (d+k*q) R := by
  induction k with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using (show Prefix d d R from fun _ _ => rfl)
  | succ k ih =>
    have s := farther h (k*q)
    rw [show d+q+k*q=d+(k+1)*q by rw [Nat.succ_mul]; omega] at s
    exact chain ih s

/-- A width containing diagonal 400 cannot repeat after eight observers. -/
theorem no_half (R d : Nat) (wide : 400≤R) : ¬ Prefix d (d+8) R := by
  intro h
  have w (j : Nat) (hj : j≤400) :
      (rows (d+400)).testBit j=(rows (d+400+8)).testBit j := by
    have x := farther h (400-j) j (by omega)
    change (rows (d+(400-j)+j)).testBit j=(rows (d+8+(400-j)+j)).testBit j at x
    simpa only [show d+(400-j)+j=d+400 by omega,show d+8+(400-j)+j=d+400+8 by omega] using x
  have bad := (exact_word_cutoff 8 400 501 (by decide) eight rows rfl (fun _ => rfl) 400).mp ⟨d+400,w⟩
  omega

private theorem late_return {R D d q : Nat}
    (onset : ∀ t, Prefix t (t+16) R ↔ D≤t) (h : Prefix d (d+q) R) (pos : 0<q) : D≤d := by
  have loop := many h D
  have large := Nat.le_mul_of_pos_right D pos
  have mid := (onset (d+D*q)).mpr (by omega)
  have shift := farther loop 16
  exact (onset d).mp (chain loop (chain mid (swap shift)))

private theorem multiple_of_sixteen {R D d q : Nat} (wide : 400≤R)
    (onset : ∀ t, Prefix t (t+16) R ↔ D≤t) (h : Prefix d (d+q) R) (late : D≤d) :
    q%16=0 := by
  apply Classical.byContradiction
  intro nonzero
  have cases : (1*q)%16=8 ∨ (2*q)%16=8 ∨ (4*q)%16=8 ∨ (8*q)%16=8 := by omega
  obtain ⟨k,hk⟩ : ∃ k : Nat,(k*q)%16=8 := by
    rcases cases with a | a | a | a
    · exact ⟨1,a⟩
    · exact ⟨2,a⟩
    · exact ⟨4,a⟩
    · exact ⟨8,a⟩
  have x := many h k
  have y := many ((onset (d+8)).mpr (by omega)) ((k*q)/16)
  have z : d+8+(k*q)/16*16=d+k*q := by omega
  rw [z] at y
  exact no_half R d wide (chain x (swap y))

/-- Every displacement before the onset has a unique record. After the
onset, precisely the sixteen residue classes distinguish all records. -/
theorem collision {D R : Nat} (wide : 400≤R) (onset : ∀ t, Prefix t (t+16) R ↔ D≤t)
    (a b : Nat) : Prefix a b R ↔ a=b ∨ (D≤a ∧ D≤b ∧ a%16=b%16) := by
  have forward (d e : Nat) (h : Prefix d e R) (ord : d<e) : D≤d ∧ d%16=e%16 := by
    let q := e-d
    have eq : d+q=e := by dsimp [q]; omega
    have hh : Prefix d (d+q) R := eq.symm ▸ h
    have late := late_return onset hh (by dsimp [q]; omega)
    have modq := multiple_of_sixteen wide onset hh late
    exact ⟨late,by omega⟩
  have back (d e : Nat) (ord : d≤e) (late : D≤d) (res : d%16=e%16) : Prefix d e R := by
    have x := many ((onset d).mpr late) ((e-d)/16)
    simpa only [show d+(e-d)/16*16=e by omega] using x
  constructor
  · intro h
    by_cases equal : a=b
    · exact Or.inl equal
    · by_cases before : a<b
      · obtain ⟨late,md⟩ := forward a b h before
        exact Or.inr ⟨late,by omega,md⟩
      · obtain ⟨late,md⟩ := forward b a (swap h) (by omega)
        exact Or.inr ⟨by omega,late,md.symm⟩
  · rintro (eq | ⟨ha,hb,md⟩)
    · exact eq ▸ (fun _ _ => rfl)
    · by_cases ord : a≤b
      · exact back a b ord ha md
      · exact swap (back b a (by omega) hb md.symm)

#print axioms no_half
#print axioms collision
end W51.Gap16Packed.Records
