import OMAStatements.S_mo_259626
open scoped BigOperators
namespace MathFleet.W28.PolynomialDistribution

theorem rect_upper {ι : Type*} (s t : Finset ι) (c : ι → ℤ) (D : ℤ)
    (hc : ∀ i j, |c i - c j| ≤ D) :
    (t.card : ℤ) * (∑ i ∈ s, c i) - (s.card : ℤ) * (∑ j ∈ t, c j)
      ≤ (s.card : ℤ) * (t.card : ℤ) * D := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, (c i - c j) := by
      simp [Finset.sum_sub_distrib, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ t, D := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (abs_le.mp (hc i j)).2
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem discr_of_split {ι : Type*} (s t : Finset ι) (c : ι → ℤ)
    (D : ℤ) (hD : 0 ≤ D) (hc : ∀ i j, |c i - c j| ≤ D) :
    |((s.card : ℤ) + t.card) * (∑ i ∈ s, c i) -
      (s.card : ℤ) * ((∑ i ∈ s, c i) + ∑ j ∈ t, c j)| ≤
      ((s.card : ℤ) + t.card) * (min s.card t.card : ℕ) * D := by
  have hprod : |((s.card : ℤ) + t.card) * (∑ i ∈ s, c i) -
      (s.card : ℤ) * ((∑ i ∈ s, c i) + ∑ j ∈ t, c j)| ≤
      (s.card : ℤ) * t.card * D := by
    rw [abs_le]
    constructor
    · nlinarith only [rect_upper t s c D hc]
    · nlinarith only [rect_upper s t c D hc]
  refine hprod.trans (mul_le_mul_of_nonneg_right ?_ hD)
  rcases le_total s.card t.card with h | h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (s.card : ℤ)]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (t.card : ℤ)]

theorem eval_emod_congr {k q : ℕ} (u v : Fin k → ℤ)
    (hv : ∀ i, u i % (q : ℤ) = v i % (q : ℤ))
    (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.eval u P % (q : ℤ) = MvPolynomial.eval v P % (q : ℤ) := by
  let f : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hmap : f ∘ u = f ∘ v := by
    funext i
    exact (ZMod.intCast_eq_intCast_iff' (u i) (v i) q).2 (hv i)
  apply (ZMod.intCast_eq_intCast_iff' _ _ q).1
  change f (MvPolynomial.eval u P) = f (MvPolynomial.eval v P)
  rw [MvPolynomial.map_eval f u P, MvPolynomial.map_eval f v P, hmap]

def residueVec {k : ℕ} (q : ℕ) (hq : 0 < q) (u : Fin k → ℤ) :
    Fin k → Fin q := fun i =>
  ⟨(u i % (q : ℤ)).toNat, by
    have hp : (0 : ℤ) < q := by exact_mod_cast hq
    have hn := Int.emod_nonneg (u i) (ne_of_gt hp)
    have hl := Int.emod_lt_of_pos (u i) hp
    omega⟩

theorem residueVec_val {k : ℕ} (q : ℕ) (hq : 0 < q) (u : Fin k → ℤ) (i : Fin k) :
    ((residueVec q hq u i : Fin q) : ℤ) = u i % (q : ℤ) := by
  have hp : (0 : ℤ) < q := by exact_mod_cast hq
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))

theorem localBound_of_residue_discrepancy
    (hdisc : ∀ (k R q : ℕ), 0 < k → 0 < q → ∀ a b : Fin k → Fin q,
      |(((OMA.S_mo_259626.ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (a i : ℤ))).card : ℤ) -
        (((OMA.S_mo_259626.ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (b i : ℤ))).card : ℤ)| ≤
        (k : ℤ) * ((q : ℤ)-1) * (2*(R : ℤ)+1)^(k-1)) :
    OMA.S_mo_259626.LocalBound := by
  classical
  intro k R q hk hq P S
  let T := OMA.S_mo_259626.ball k R
  let good (u : Fin k → ℤ) := ∃ i ∈ S, MvPolynomial.eval u P % (q : ℤ) = i.val
  let G := Finset.univ.filter (fun v : Fin k → Fin q =>
    ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)
  let ρ := @residueVec k q hq
  let c (v : Fin k → Fin q) : ℤ := (T.filter (fun u => ρ u = v)).card
  let D := (k : ℤ) * ((q : ℤ)-1) * (2*(R : ℤ)+1)^(k-1)
  have hD : 0 ≤ D := by
    have hq' : (1 : ℤ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq'))
      (pow_nonneg (by positivity) _)
  have hfiber (v : Fin k → Fin q) :
      T.filter (fun u => ρ u = v) = T.filter (fun u => ∀ i, u i % (q : ℤ) = (v i : ℤ)) := by
    ext u
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro rfl
      exact fun i => (residueVec_val q hq u i).symm
    · intro hh
      funext i
      apply Fin.ext
      exact_mod_cast ((residueVec_val q hq u i).trans (hh i))
  have hc (v w : Fin k → Fin q) : |c v - c w| ≤ D := by
    dsimp only [c]
    rw [hfiber, hfiber]
    exact hdisc k R q hk hq v w
  have hmem (u : Fin k → ℤ) : ρ u ∈ G ↔ good u := by
    have hm : ∀ j, u j % (q : ℤ) = (ρ u j : ℤ) % (q : ℤ) := by
      intro j
      change u j % (q : ℤ) = (residueVec q hq u j : ℤ) % (q : ℤ)
      rw [residueVec_val]
      simp
    have hp := eval_emod_congr u (fun j => (ρ u j : ℤ)) hm P
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, good]
    rw [hp]
  have hweight (V : Finset (Fin k → Fin q)) :
      ∑ v ∈ V, c v = ((T.filter (fun u => ρ u ∈ V)).card : ℤ) := by
    dsimp only [c]
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter T V ρ)
  have hfilter : T.filter (fun u => ρ u ∈ G) = T.filter good := by
    ext u
    simp only [Finset.mem_filter, hmem]
  have hgood : ∑ v ∈ G, c v = ((T.filter good).card : ℤ) := (hweight G).trans (by rw [hfilter])
  have hall : (∑ v ∈ G, c v) + ∑ v ∈ Gᶜ, c v = (T.card : ℤ) := by
    rw [Finset.sum_add_sum_compl G c, hweight Finset.univ]
    simp
  have hcount : G.card + Gᶜ.card = q^k := by
    simpa using Finset.card_add_card_compl G
  have hqpow : (G.card : ℤ) + Gᶜ.card = (q : ℤ)^k := by exact_mod_cast hcount
  have hcomp : Gᶜ.card = q^k - G.card := by omega
  have hle : G.card ≤ q^k := by omega
  have hb := discr_of_split G Gᶜ c D hD hc
  rw [hqpow, hall, hgood, hcomp] at hb
  first
  | simpa only [D, mul_assoc] using hb
  | simpa only [D, Nat.cast_min, Nat.cast_sub hle, Nat.cast_pow, mul_assoc] using hb
  | simpa only [D, Nat.cast_min, Nat.cast_sub hq, Nat.cast_sub hle, Nat.cast_one,
      Nat.cast_pow, mul_assoc] using hb

end MathFleet.W28.PolynomialDistribution
