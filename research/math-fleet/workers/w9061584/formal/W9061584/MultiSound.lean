import W9061584.SmallSound

namespace W9061584.Search

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem multi_formula (m r z lo : ℕ) :
    tailReject (m+2) r z lo =
      if r < lo^(m+2) ∨ z ≤ r ∨ r%2=0 then true
      else if (m+1=1 && squarefreePairPossible r z lo) then false else
        match smallFactor r (m+2) (primes.size+1) 0 with
        | none => false
        | some 0 => true
        | some p =>
          if p<lo then true else
          match peel p 74 r 1 with
          | none => false
          | some (rest,gs) =>
            if z%gs ≠ 0 then true else tailReject (m+1) rest (z/gs) (p+1) := by rfl

theorem tailReject_sound (table : ∀ p, p.Prime → PrimeBarrier p)
    {lo m r z : ℕ} (h : TailFactors lo m r z) : tailReject m r z lo = false := by
  induction h with
  | nil lo => rfl
  | @cons lo p e m r z hp ho hl he h ih =>
    cases m with
    | zero =>
      cases h
      simpa only [Nat.mul_one] using tailReject_singleton hp ho hl he
    | succ m =>
      have full := TailFactors.cons hp ho hl he h
      obtain ⟨hb,hr,hood,_,hz⟩ := full.bounds
      change lo^(m+2) ≤ p^e*r at hb
      have hh := hz (by omega)
      have hodd : (p^e*r)%2 ≠ 0 := by obtain ⟨k,hk⟩ := hood; omega
      have houter : ¬(p^e*r < lo^(m+2) ∨ geomSum p e*z ≤ p^e*r ∨ (p^e*r)%2=0) := by omega
      rw [multi_formula,if_neg houter]
      split
      · rfl
      rename_i hskip
      have hcap : p^(max 3 (m+2)) ≤ p^e*r := by
        rcases tail_cube_or_pair hp ho he h with hc|⟨hm,hq⟩
        · exact hc
        · subst m
          simp [hq lo hl] at hskip
      have hd : p ∣ p^e*r := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have own := TailFactors.cons hp ho (le_refl p) he h
      have hsr := smallFactor_correct (table p hp) hd
        (fun u hu hu' => own.small_prime_free hu hu') hcap (primes.size+1) 0 (by omega)
      cases hs : smallFactor (p^e*r) (m+2) (primes.size+1) 0 with
      | none => rfl
      | some v =>
        have hv := hsr v hs
        subst v
        have pn := hp.ne_zero
        cases p with
        | zero => contradiction
        | succ p =>
          simp only [show ¬p+1<lo by omega,if_false]
          cases hpq : peel (p+1) 74 ((p+1)^e*r) 1 with
          | none => rfl
          | some pair =>
            obtain ⟨r',g⟩ := pair
            have hn : r%(p+1) ≠ 0 := by
              intro hz
              exact h.small_prime_free hp (by omega) (Nat.dvd_of_mod_eq_zero hz)
            obtain ⟨hr',hg⟩ := peel_sound hp.pos hn 74 e 1 r' g hpq
            have hg' : g=geomSum (p+1) e := by simpa [geomSum] using hg
            clear hg
            subst r'; subst g
            have hgpos : 0 < geomSum (p+1) e := by
              unfold geomSum
              exact Nat.add_pos_left (pow_pos hp.pos _) _
            simpa [Nat.mul_div_cancel_left _ hgpos] using ih

end W9061584.Search
