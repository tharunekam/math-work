import Mathlib

/- Concrete Lucas base and last elliptic row of the PARI certificate
   raw SHA-256 c320522248a5d9fe05f85e3a6d7e8bf29b736542acc89628d9fb1984ebd6125f.
   For a standalone multi-file compile import the two preceding artifacts,
   or concatenate their bodies following the single Mathlib import. -/
namespace W39ECPPTerminal

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ r ∈ l, Nat.Prime r) → q ∣ l.prod → q ∈ l := by
  intro l
  induction l with
  | nil =>
    intro _ hd
    exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    intro hp hd
    have hdiv : q ∣ a * l.prod := by simpa using hd
    rcases hq.dvd_mul.mp hdiv with ha | hl
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).mp ha))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hp r (List.mem_cons_of_mem a hr)) hl))

private theorem lucas_of_factor_list (n : ℕ) (a : ZMod n) (fs : List ℕ)
    (hf : fs.prod = n - 1) (hp : ∀ r ∈ fs, Nat.Prime r)
    (hpow : a ^ (n - 1) = 1)
    (hmod : ∀ r ∈ fs, a ^ ((n - 1) / r) ≠ 1) : n.Prime := by
  apply lucas_primality n a hpow
  intro q hq hd
  exact hmod q (prime_mem_of_dvd_prod hq fs hp (hf.symm ▸ hd))

theorem prime1897318249 : Nat.Prime 1897318249 := by
  apply lucas_of_factor_list 1897318249 13 [2, 2, 2, 3, 7, 83, 136067] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (13 : ZMod 1897318249) ^ 1897318248 = 1
    reduce_mod_char <;> decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 1897318249) ^ 948659124 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 948659124 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 948659124 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 632439416 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 271045464 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 22859256 ≠ 1
      reduce_mod_char <;> decide
    · change (13 : ZMod 1897318249) ^ 13944 ≠ 1
      reduce_mod_char <;> decide

theorem prime26399286116587 : Nat.Prime 26399286116587 := by
  apply lucas_of_factor_list 26399286116587 2 [2, 3, 3, 773, 1897318249] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime1897318249
  · change (2 : ZMod 26399286116587) ^ 26399286116586 = 1
    reduce_mod_char <;> decide
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 26399286116587) ^ 13199643058293 ≠ 1
      reduce_mod_char <;> decide
    · change (2 : ZMod 26399286116587) ^ 8799762038862 ≠ 1
      reduce_mod_char <;> decide
    · change (2 : ZMod 26399286116587) ^ 8799762038862 ≠ 1
      reduce_mod_char <;> decide
    · change (2 : ZMod 26399286116587) ^ 34151728482 ≠ 1
      reduce_mod_char <;> decide
    · change (2 : ZMod 26399286116587) ^ 13914 ≠ 1
      reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem row208_scalar :
    Hex.ECPP.computedBits 672042693148404895903 0 238652532808486653298 26399286116587
      (.affine 184380041945763092625 651451928954649962892) 45 .infinity = some .infinity := by
  rfl

theorem row208_prime : Nat.Prime 672042693148404895903 := by
  apply W39ElementaryECPP.prime_of_reduced_torsion (q := 26399286116587)
    (by decide) prime26399286116587 (by
      have hs : Nat.sqrt 672042693148404895903 < 34359738368 := Nat.sqrt_lt'.2 (by decide)
      omega)
  intro p hpFact hp
  exact Hex.ECPP.reduced_torsion_of_computedBits
    (n := 672042693148404895903) (q := 26399286116587) (k := 45)
    (a := 0) (b := 238652532808486653298)
    (x := 184380041945763092625) (y := 651451928954649962892) (inv := 501940332038297884199)
    (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)
    row208_scalar p hp

end W39ECPPTerminal
