prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Lcm

namespace IntegerPairMatching

/-- The positive one-based slot y in (m,m+H] meets row d. -/
def Hit (m H d y : Nat) : Prop := 0 < y ∧ y ≤ H ∧ d ∣ m+y

def Sole (m H d y : Nat) : Prop :=
  Hit m H d y ∧ ∀ z, Hit m H d z → z = y

def PairMatches (m H d e : Nat) : Prop :=
  ∃ x y, Hit m H d x ∧ Hit m H e y ∧ x ≠ y

theorem hit_exists {m H d : Nat} (hd : 0 < d) (hH : d ≤ H) :
    ∃ y, Hit m H d y := by
  have hr := Nat.mod_lt m hd
  have hdiv := Nat.div_add_mod m d
  refine ⟨d-m%d, by omega, by omega, ⟨m/d+1, ?_⟩⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem gap {m d x y : Nat} (hxy : x < y)
    (hx : d ∣ m+x) (hy : d ∣ m+y) : d ≤ y-x := by
  have h := Nat.dvd_sub hy hx
  have eq : m+y-(m+x) = y-x := by omega
  rw [eq] at h
  exact Nat.le_of_dvd (by omega) h

theorem sole_iff {m H d y : Nat} (hd : 0 < d) (hH : d ≤ H) :
    Sole m H d y ↔ d ∣ m+y ∧ y ≤ d ∧ H < y+d := by
  constructor
  · rintro ⟨⟨hy, hyH, hv⟩, unique⟩
    refine ⟨hv, ?_, ?_⟩
    · by_cases h : y ≤ d
      · exact h
      · have div := Nat.dvd_sub hv (Nat.dvd_refl d)
        have eq : (m+y)-d = m+(y-d) := by omega
        rw [eq] at div
        have bad := unique (y-d) ⟨by omega, by omega, div⟩
        omega
    · by_cases h : H < y+d
      · exact h
      · have div := Nat.dvd_add hv (Nat.dvd_refl d)
        have eq : (m+y)+d = m+(y+d) := by omega
        rw [eq] at div
        have bad := unique (y+d) ⟨by omega, by omega, div⟩
        omega
  · rintro ⟨hv, hy, htop⟩
    refine ⟨⟨by omega, by omega, hv⟩, ?_⟩
    rintro z ⟨hz, hzH, hdiv⟩
    by_cases hzlo : z < y
    · have sep := gap hzlo hdiv hv
      omega
    · by_cases hzhi : y < z
      · have sep := gap hzhi hv hdiv
        omega
      · omega

theorem shared_sole_iff {m H d e y : Nat} (hd : 0 < d) (hde : d ≤ e) (hH : e ≤ H) :
    (Sole m H d y ∧ Sole m H e y) ↔
      d.lcm e ∣ m+y ∧ y ≤ d ∧ H < y+d := by
  rw [sole_iff hd (by omega), sole_iff (d := e) (by omega) hH, Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨⟨hv, hy, ht⟩, ⟨hw, _, _⟩⟩
    exact ⟨⟨hv, hw⟩, hy, ht⟩
  · rintro ⟨⟨hv, hw⟩, hy, ht⟩
    exact ⟨⟨hv, hy, ht⟩, ⟨hw, by omega, by omega⟩⟩

theorem no_matching_iff {m H d e : Nat} (hd : 0 < d) (hde : d ≤ e) (hH : e ≤ H) :
    (¬ PairMatches m H d e) ↔ ∃ y, Sole m H d y ∧ Sole m H e y := by
  constructor
  · intro no
    obtain ⟨x, hx⟩ := hit_exists (m := m) hd (Nat.le_trans hde hH)
    obtain ⟨y, hy⟩ := hit_exists (m := m) (d := e) (by omega) hH
    have same (a b : Nat) (ha : Hit m H d a) (hb : Hit m H e b) : a = b := by
      by_cases eq : a = b
      · exact eq
      · exact False.elim (no ⟨a, b, ha, hb, eq⟩)
    have eq := same x y hx hy
    subst y
    exact ⟨x, ⟨hx, fun z hz => same z x hz hy⟩,
      ⟨hy, fun z hz => (same x z hx hz).symm⟩⟩
  · rintro ⟨y, ⟨_, hd'⟩, ⟨_, he'⟩⟩ ⟨u, v, hu, hv, ne⟩
    exact ne ((hd' u hu).trans (he' v hv).symm)

theorem failure_residues_iff {m H d e : Nat} (hd : 0 < d) (hde : d ≤ e) (hH : e ≤ H) :
    (¬ PairMatches m H d e) ↔ ∃ y, d.lcm e ∣ m+y ∧ y ≤ d ∧ H < y+d := by
  rw [no_matching_iff hd hde hH]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (shared_sole_iff hd hde hH).1 hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (shared_sole_iff hd hde hH).2 hy⟩

/-- The sharp width over every shift for a pair is max e (2*d). -/
theorem uniform_pair_iff {H d e : Nat} (hd : 0 < d) (hde : d ≤ e) :
    (∀ m, PairMatches m H d e) ↔ e ≤ H ∧ d+d ≤ H := by
  constructor
  · intro matchAll
    obtain ⟨_, y, _, ⟨hy, hyH, hdiv⟩, _⟩ := matchAll 0
    have heH : e ≤ H :=
      Nat.le_trans (Nat.le_of_dvd hy (by simpa using hdiv)) hyH
    refine ⟨heH, ?_⟩
    by_cases h : d+d ≤ H
    · exact h
    · have positive := Nat.lcm_pos hd (Nat.lt_of_lt_of_le hd hde)
      have bound := Nat.le_of_dvd positive (Nat.dvd_lcm_left d e)
      have eq : d.lcm e-d+d = d.lcm e := by omega
      have div : d.lcm e ∣ (d.lcm e-d)+d := by rw [eq]; exact Nat.dvd_refl _
      have no := (failure_residues_iff (m := d.lcm e-d) hd hde heH).2
        ⟨d, div, Nat.le_refl _, by omega⟩
      exact False.elim (no (matchAll _))
  · rintro ⟨heH, twice⟩ m
    by_cases ok : PairMatches m H d e
    · exact ok
    · obtain ⟨y, _, hy, ht⟩ := (failure_residues_iff hd hde heH).1 ok
      omega

#print axioms hit_exists
#print axioms sole_iff
#print axioms shared_sole_iff
#print axioms no_matching_iff
#print axioms failure_residues_iff
#print axioms uniform_pair_iff

end IntegerPairMatching
