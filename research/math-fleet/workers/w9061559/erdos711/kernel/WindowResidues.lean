import Init

/-! Offset form of the open-interval matching problem in Erdős 711.
The same admissible offset may be witnessed by different matchings of the
remaining divisors. This is essential when checking several residue classes. -/

namespace WindowResidues

def Matching {I S : Type} (edge : I → S → Prop) : Prop :=
  ∃ f : I → S, Function.Injective f ∧ ∀ i, edge i (f i)

def CanLeave {I S : Type} (edge : I → S → Prop) (q : I) (s : S) : Prop :=
  ∃ f : {i : I // i ≠ q} → S,
    Function.Injective f ∧ (∀ i, edge i.val (f i)) ∧ ∀ i, f i ≠ s

/-- The deleted index can be put back exactly when some available neighbor
can be left unused by a matching of all other indices. -/
theorem matching_iff_canLeave {I S : Type} (edge : I → S → Prop) (q : I) :
    Matching edge ↔ ∃ s, edge q s ∧ CanLeave edge q s := by
  constructor
  · rintro ⟨f, inj, ok⟩
    refine ⟨f q, ok q, fun i => f i.val, ?_, fun i => ok i.val, ?_⟩
    · intro i j h
      exact Subtype.ext (inj h)
    · intro i h
      exact i.property (inj h)
  · rintro ⟨s, ok, f, inj, good, free⟩
    classical
    let g (i : I) : S := if h : i = q then s else f ⟨i, h⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = q
      · by_cases hj : j = q
        · exact hi.trans hj.symm
        · exact False.elim (free ⟨j, hj⟩ (by simpa [g, hi, hj] using hij.symm))
      · by_cases hj : j = q
        · exact False.elim (free ⟨i, hi⟩ (by simpa [g, hi, hj] using hij))
        · exact congrArg Subtype.val (inj (show f ⟨i, hi⟩ = f ⟨j, hj⟩ by
            simpa [g, hi, hj] using hij))
    · intro i
      by_cases hi : i = q
      · simpa [g, hi] using ok
      · simpa [g, hi] using good ⟨i, hi⟩

def Slot (L : Nat) := {s : Nat // 0 < s ∧ s < L}

def DvdEdge {n L : Nat} (m : Nat) (i : Fin n) (s : Slot L) : Prop :=
  (i.val + 1) ∣ m + s.val

/-- The offset graph is exactly the open interval formulation with natural
number representatives. The equality also covers empty intervals. -/
theorem matching_iff_tuple (n m L : Nat) :
    Matching (@DvdEdge n L m) ↔
    ∃ a : Fin n → Nat, Function.Injective a ∧
      ∀ i, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i := by
  constructor
  · rintro ⟨f, inj, ok⟩
    refine ⟨fun i => m + (f i).val, ?_, ?_⟩
    · intro i j h
      apply inj
      exact Subtype.ext (Nat.add_left_cancel h)
    · intro i
      have hs := (f i).property
      change m < m + (f i).val ∧ m + (f i).val < m + L ∧ (i.val + 1) ∣ m + (f i).val
      exact ⟨by omega, by omega, ok i⟩
  · rintro ⟨a, inj, ok⟩
    let f (i : Fin n) : Slot L := ⟨a i - m, by have h := ok i; constructor <;> omega⟩
    have recover (i : Fin n) : m + (f i).val = a i := by
      have h := ok i
      change m + (a i - m) = a i
      omega
    refine ⟨f, ?_, ?_⟩
    · intro i j h
      exact inj ((recover i).symm.trans ((congrArg (fun x : Slot L => m + x.val) h).trans (recover j)))
    · intro i
      change i.val + 1 ∣ m + (f i).val
      rw [recover]
      exact (ok i).2.2

/-- Congruent left endpoints for every retained modulus give identical
available offsets for the deleted modulus. -/
theorem canLeave_congr {n L m m' : Nat} (q : Fin n)
    (h : ∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) (s : Slot L) :
    CanLeave (DvdEdge m) q s ↔ CanLeave (DvdEdge m') q s := by
  have iffAt (i : {j : Fin n // j ≠ q}) (v : Slot L) :
      DvdEdge m i.val v ↔ DvdEdge m' i.val v := by
    unfold DvdEdge
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod_eq_add_mod_right v.val (h i.val i.property)]
  constructor
  · rintro ⟨f, inj, ok, free⟩
    exact ⟨f, inj, fun i => (iffAt i (f i)).mp (ok i), free⟩
  · rintro ⟨f, inj, ok, free⟩
    exact ⟨f, inj, fun i => (iffAt i (f i)).mpr (ok i), free⟩

/-- For an entire class of left endpoints with fixed residues at all other
moduli, only the residue at q must be tested against the available slots. -/
theorem match_iff_residueHit {n L m m' : Nat} (q : Fin n)
    (h : ∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) :
    Matching (@DvdEdge n L m') ↔
      ∃ s : Slot L, (m' % (q.val + 1) + s.val) % (q.val + 1) = 0 ∧
        CanLeave (DvdEdge m) q s := by
  rw [matching_iff_canLeave _ q]
  apply exists_congr
  intro s
  unfold DvdEdge at *
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  exact and_congr_right fun _ => (canLeave_congr q h s).symm

/-- A modulus above half the row count divides no other row modulus.
For a prime deleted row this is the coprimality condition needed by CRT. -/
theorem large_modulus_not_dvd_other {n : Nat} (q i : Fin n)
    (hq : n < 2 * (q.val + 1)) (hne : i ≠ q) :
    ¬ (q.val + 1) ∣ (i.val + 1) := by
  rintro ⟨k, hk⟩
  by_cases hz : k = 0
  · simp [hz] at hk
  by_cases ho : k = 1
  · apply hne
    apply Fin.ext
    simpa [ho] using hk
  have htwo : 2 ≤ k := by omega
  have hbound := Nat.mul_le_mul_left (q.val + 1) htwo
  rw [← hk] at hbound
  have hi := i.isLt
  omega

/-- If every residue of the deleted modulus occurs with these retained
residues, a single fixed set of available offsets characterizes all windows
in the class, including endpoints with no extension. -/
theorem all_windows_iff_cover {n m L : Nat} (q : Fin n)
    (realize : ∀ r : Fin (q.val + 1), ∃ m' : Nat,
      (∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) ∧
        m' % (q.val + 1) = r.val) :
    (∀ m', (∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) →
      Matching (@DvdEdge n L m')) ↔
    (∀ r : Fin (q.val + 1), ∃ s : Slot L,
      (r.val + s.val) % (q.val + 1) = 0 ∧ CanLeave (DvdEdge m) q s) := by
  constructor
  · intro all r
    obtain ⟨m', same, hr⟩ := realize r
    obtain ⟨s, hit, free⟩ := (match_iff_residueHit q same).mp (all m' same)
    exact ⟨s, hr ▸ hit, free⟩
  · intro cover m' same
    apply (match_iff_residueHit q same).mpr
    exact cover ⟨m' % (q.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

end WindowResidues
