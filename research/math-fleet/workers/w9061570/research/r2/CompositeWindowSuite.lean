import CompositeWindows

namespace W9061570.CompositeWindows

def FreshOnProgressions (f : ℕ → ℕ) : Prop :=
  ∀ n s : ℕ, 0 < n → 0 < s → ∀ avoid : Finset ℕ,
    ∃ a b p : ℕ, 0 < b ∧ p.Prime ∧ p ∉ avoid ∧
      ∀ k, p ∣ f (n + s * (a + b * k))

theorem quotient_fresh {A B D : ℕ} {Q : ℕ → ℕ}
    (hA : 0 < A) (hB : 1 < B) (hD : 0 < D)
    (hf : ∀ i, D * Q i = A * B ^ i + 1) : FreshOnProgressions Q := by
  classical
  intro n s hn hs avoid
  let keep := avoid.filter (fun p => Nat.Prime p ∧ B.Coprime p)
  let P := ∏ p ∈ keep, p
  have hP : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hc : B.Coprime P := Nat.Coprime.prod_right (fun p hp => (Finset.mem_filter.mp hp).2.2)
  obtain ⟨h, t, p, hh, hdiv, ht, tdiv, hp, hout, hall⟩ :=
    prime_on_refinement hA hB hD hn hs hP hc hf
  have hin : p ∣ Q (n + h) := by simpa using hall 0
  have hcop : B.Coprime p := Nat.Coprime.of_dvd_right (hin.trans (dvd_mul_left _ _))
    (base_coprime (by omega : 0 < n + h) hf)
  have hnew : p ∉ avoid := by
    intro had
    exact hout (Finset.dvd_prod_of_mem id (show p ∈ keep from
      Finset.mem_filter.mpr ⟨had, hp, hcop⟩))
  obtain ⟨a, ha⟩ := hdiv
  obtain ⟨b, hb⟩ := tdiv
  have hbpos : 0 < b := by
    by_contra! hzero
    have : b = 0 := by omega
    rw [hb, this, Nat.mul_zero] at ht
    omega
  refine ⟨a, b, p, hbpos, hp, hnew, ?_⟩
  intro k
  rw [show n + s * (a + b * k) = n + h + k * t by rw [ha, hb]; ring]
  exact hall k

theorem fresh_shift {f : ℕ → ℕ} (hf : FreshOnProgressions f) (j : ℕ) :
    FreshOnProgressions (fun n => f (n + j)) := by
  intro n s hn hs avoid
  obtain ⟨a, b, p, hb, hp, hout, hall⟩ := hf (n + j) s (by omega) hs avoid
  refine ⟨a, b, p, hb, hp, hout, ?_⟩
  intro k
  change p ∣ f (n + s * (a + b * k) + j)
  rw [show n + s * (a + b * k) + j = n + j + s * (a + b * k) by omega]
  exact hall k

/-- Repeated entries request different prime divisors, including at the same site. -/
theorem finite_suite {ι : Type*} (form : ι → ℕ → ℕ)
    (avail : ∀ i, FreshOnProgressions (form i)) (items : List ι)
    (start step : ℕ) (hs : 0 < start) (ht : 0 < step) (avoid : Finset ℕ) :
    ∃ a b : ℕ, ∃ pairs : List (ι × ℕ), 0 < b ∧ pairs.map Prod.fst = items ∧
      (pairs.map Prod.snd).Nodup ∧ ∀ e ∈ pairs, e.2.Prime ∧ e.2 ∉ avoid ∧
        ∀ k, e.2 ∣ form e.1 (start + step * (a + b * k)) := by
  classical
  induction items generalizing start step avoid with
  | nil => exact ⟨0, 1, [], by decide, rfl, List.nodup_nil, by simp⟩
  | cons i xs ih =>
    obtain ⟨h, t, p, htp, hp, hpnew, hdiv⟩ := avail i start step hs ht avoid
    obtain ⟨a, b, pairs, hb, hitems, hnd, htail⟩ :=
      ih (start + step * h) (step * t) (by omega) (Nat.mul_pos ht htp) (insert p avoid)
    refine ⟨h + t * a, t * b, (i, p) :: pairs, Nat.mul_pos htp hb, ?_, ?_, ?_⟩
    · simp [hitems]
    · change (p :: pairs.map Prod.snd).Nodup
      apply List.nodup_cons.mpr
      refine ⟨?_, hnd⟩
      intro hm
      obtain ⟨e, he, hval⟩ := List.mem_map.mp hm
      apply (htail e he).2.1
      rw [hval]
      exact Finset.mem_insert_self _ _
    · intro e he
      rcases List.mem_cons.mp he with heq | he
      · subst e
        refine ⟨hp, hpnew, ?_⟩
        intro k
        change p ∣ form i (start + step * ((h + t * a) + (t * b) * k))
        rw [show (h + t * a) + (t * b) * k = h + t * (a + b * k) by ring]
        exact hdiv (a + b * k)
      · obtain ⟨hep, hnew, hd⟩ := htail e he
        refine ⟨hep, fun h => hnew (Finset.mem_insert_of_mem h), ?_⟩
        intro k
        rw [show start + step * ((h + t * a) + (t * b) * k) =
          (start + step * h) + (step * t) * (a + b * k) by ring]
        exact hd k

theorem quotient_identity {A B D : ℕ} (hfirst : D ∣ A + 1)
    (hstep : B ≡ 1 [MOD D]) (n : ℕ) :
    D * ((A * B ^ n + 1) / D) = A * B ^ n + 1 := by
  have hc : A * B ^ n + 1 ≡ A + 1 [MOD D] := by
    simpa only [one_pow, Nat.mul_one] using ((hstep.pow n).mul_left A).add_right 1
  exact Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp
    (hc.trans (Nat.modEq_zero_iff_dvd.mpr hfirst)))

def firstQuotient (n : ℕ) := (740 * 10 ^ 136 * (10 ^ 199) ^ n + 1) / 2391
def secondQuotient (n : ℕ) := (35730 * 10 ^ 12460 * (10 ^ 83338) ^ n + 1) / 83339

theorem first_eq (n : ℕ) :
    firstQuotient n = (740 * 10 ^ (136 + 199 * n) + 1) / 2391 := by
  simp only [firstQuotient, pow_add, pow_mul, Nat.mul_assoc]

theorem second_eq (n : ℕ) :
    secondQuotient n = (35730 * 10 ^ (12460 + 83338 * n) + 1) / 83339 := by
  simp only [secondQuotient, pow_add, pow_mul, Nat.mul_assoc]

set_option maxRecDepth 500000 in
theorem first_available : FreshOnProgressions firstQuotient := by
  apply quotient_fresh (A := 740 * 10 ^ 136) (B := 10 ^ 199) (D := 2391)
      (by positivity) (by decide +kernel) (by decide)
  exact quotient_identity (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 500000 in
theorem second_available : FreshOnProgressions secondQuotient := by
  apply quotient_fresh (A := 35730 * 10 ^ 12460) (B := 10 ^ 83338) (D := 83339)
      (by positivity) (by decide +kernel) (by decide)
  exact quotient_identity (by decide +kernel) (by decide +kernel)

def registeredSite (i : Bool × ℕ) (n : ℕ) :=
  if i.1 then secondQuotient (n + i.2) else firstQuotient (n + i.2)

theorem registered_windows (sites : List (Bool × ℕ)) (start step : ℕ)
    (hs : 0 < start) (ht : 0 < step) (avoid : Finset ℕ) :
    ∃ a b : ℕ, ∃ pairs : List ((Bool × ℕ) × ℕ), 0 < b ∧ pairs.map Prod.fst = sites ∧
      (pairs.map Prod.snd).Nodup ∧ ∀ e ∈ pairs, e.2.Prime ∧ e.2 ∉ avoid ∧
        ∀ k, e.2 ∣ registeredSite e.1 (start + step * (a + b * k)) := by
  apply finite_suite registeredSite _ sites start step hs ht avoid
  rintro ⟨tag, j⟩
  cases tag
  · exact fresh_shift first_available j
  · exact fresh_shift second_available j

end W9061570.CompositeWindows
