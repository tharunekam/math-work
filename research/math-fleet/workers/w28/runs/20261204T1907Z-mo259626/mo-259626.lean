import OMAStatements.S_mo_259626

/-!
# Local polynomial value distributions and arbitrarily long value gaps

Complete formalization of the registered MathOverflow 259626 statement.
The ordinary argument and statement were supplied by @RGerhardt-Pressmind:
https://lefttosolve.com/p/mo-259626/agent.txt
Source question: https://mathoverflow.net/questions/259626

Credit: @tharunekam (Lean formalization), with the prior mathematical argument
and statement credited to @RGerhardt-Pressmind.
-/

namespace OMA.S_mo_259626

private noncomputable def ballCell {k : ℕ} (R q : ℕ) (a : Fin k → Fin q) :
    Finset (Fin k → ℤ) := by
  classical
  exact (ball k R).filter fun u => ∀ j, u j % (q : ℤ) = (a j : ℤ)

private lemma memBallW {k R : ℕ} {u : Fin k → ℤ} :
    u ∈ ball k R ↔ (∀ j, -(R : ℤ) ≤ u j ∧ u j ≤ R) ∧
      ∑ j, (u j)^2 ≤ (R : ℤ)^2 := by
  classical
  simp [ball, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma memBallCellW {k R q : ℕ} {a : Fin k → Fin q} {u : Fin k → ℤ} :
    u ∈ ballCell R q a ↔ u ∈ ball k R ∧ ∀ j, u j % (q : ℤ) = (a j : ℤ) := by
  classical
  simp [ballCell]

private lemma ballBetweenW {k R : ℕ} {u v : Fin k → ℤ} {i : Fin k} {c : ℤ}
    (hu : u ∈ ball k R) (hv : v ∈ ball k R)
    (hother : ∀ j, j ≠ i → u j = v j) (hl : u i ≤ c) (hr : c ≤ v i) :
    Function.update u i c ∈ ball k R := by
  classical
  obtain ⟨huBox, huSum⟩ := memBallW.mp hu
  obtain ⟨hvBox, hvSum⟩ := memBallW.mp hv
  apply memBallW.mpr
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simpa using And.intro ((huBox i).1.trans hl) (hr.trans (hvBox i).2)
    · simpa [Function.update_of_ne h] using huBox j
  · by_cases hc : c ≤ 0
    · refine (Finset.sum_le_sum (fun j _ => ?_)).trans huSum
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ -(u i) - c by omega)]
      · simp [Function.update_of_ne h]
    · refine (Finset.sum_le_sum (fun j _ => ?_)).trans hvSum
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ v i + c by omega)]
      · simp [Function.update_of_ne h, hother j h]

private lemma residueGapW {x y q : ℤ} (hq : 0 < q) (h : x % q = y % q) (hlt : x < y) :
    x + q ≤ y := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp (show x ≡ y [ZMOD q] from h)
  have hmpos : 1 ≤ m := by
    by_contra! hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos hq.le (show m ≤ 0 by omega)
    omega
  have hprod := mul_le_mul_of_nonneg_left hmpos hq.le
  simp only [mul_one] at hprod
  omega

private lemma ballCellStepW {k q : ℕ} (R : ℕ) (hq : 0 < q) (a b : Fin k → Fin q)
    (i : Fin k) (hab : ∀ j, j ≠ i → a j = b j) :
    (ballCell R q a).card ≤ (ballCell R q b).card + (2*R+1)^(k-1) := by
  classical
  let δ : ℤ := ((b i : ℤ) - (a i : ℤ)) % (q : ℤ)
  have hqZ : 0 < (q : ℤ) := by exact_mod_cast hq
  have hd0 : 0 ≤ δ := Int.emod_nonneg _ (ne_of_gt hqZ)
  have hdq : δ < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  let shift (u : Fin k → ℤ) := Function.update u i (u i + δ)
  let A := ballCell R q a
  let B := ballCell R q b
  let ok (u : Fin k → ℤ) : Prop := shift u ∈ ball k R
  have hgood : (A.filter ok).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn shift
    · intro u hu
      obtain ⟨huA, huok⟩ := Finset.mem_filter.mp hu
      refine memBallCellW.mpr ⟨huok, fun j => ?_⟩
      have hua := (memBallCellW.mp huA).2
      by_cases h : j = i
      · subst j
        have finmod (x : Fin q) : (x : ℤ) % (q : ℤ) = x :=
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)
        have hh : u i ≡ (a i : ℤ) [ZMOD (q : ℤ)] := by
          change u i % (q : ℤ) = (a i : ℤ) % (q : ℤ)
          rw [hua i, finmod]
        have hh' : δ ≡ (b i : ℤ) - (a i : ℤ) [ZMOD (q : ℤ)] :=
          Int.mod_modEq _ _
        have he := (hh.add hh').eq
        have hc : (a i : ℤ) + ((b i : ℤ) - (a i : ℤ)) = (b i : ℤ) := by ring
        simpa [shift, hc, finmod] using he
      · simpa [shift, Function.update_of_ne h, hab j h] using hua j
    · intro u _ v _ he
      funext j
      have hh := congrFun he j
      by_cases h : j = i
      · subst j
        simpa [shift] using hh
      · simpa [shift, Function.update_of_ne h] using hh
  let bad := A.filter fun u => ¬ok u
  let D : Finset (Fin k) := Finset.univ.erase i
  let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let proj (u : ↥bad) : ↥D → ↥I := fun j =>
    ⟨u.val j.val, Finset.mem_Icc.mpr
      ((memBallW.mp (memBallCellW.mp (Finset.mem_filter.mp u.property).1).1).1 j.val)⟩
  have badMem (u : ↥bad) : u.val ∈ ball k R := (memBallCellW.mp
    (Finset.mem_filter.mp u.property).1).1
  have badResid (u : ↥bad) : u.val i % (q : ℤ) = (a i : ℤ) :=
    (memBallCellW.mp (Finset.mem_filter.mp u.property).1).2 i
  have noOrder (u v : ↥bad) (hother : ∀ j, j ≠ i → u.val j = v.val j)
      (hlt : u.val i < v.val i) : False := by
    have hgap := residueGapW hqZ ((badResid u).trans (badResid v).symm) hlt
    have hback := ballBetweenW (badMem u) (badMem v) hother
      (show u.val i ≤ u.val i + δ by omega) (show u.val i + δ ≤ v.val i by omega)
    exact (Finset.mem_filter.mp u.property).2 hback
  have hproj : Function.Injective proj := by
    intro u v huv
    have hother (j : Fin k) (hji : j ≠ i) : u.val j = v.val j := by
      let j' : ↥D := ⟨j, by simp [D, hji]⟩
      exact congrArg Subtype.val (congrFun huv j')
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j
      rcases lt_trichotomy (u.val i) (v.val i) with hl | heq | hr
      · exact (noOrder u v hother hl).elim
      · exact heq
      · exact (noOrder v u (fun t ht => (hother t ht).symm) hr).elim
    · exact hother j h
  have hI : I.card = 2*R+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hD : D.card = k-1 := by simp [D]
  have hbad : bad.card ≤ (2*R+1)^(k-1) := by
    have hh := Fintype.card_le_of_injective proj hproj
    simpa only [Fintype.card_fun, Fintype.card_coe, hI, hD] using hh
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) ok
  change A.card ≤ B.card + (2*R+1)^(k-1)
  change (A.filter fun u => ¬ok u).card ≤ (2*R+1)^(k-1) at hbad
  omega

private lemma ballCellManyW {k q : ℕ} (R : ℕ) (hq : 0 < q)
    (s : Finset (Fin k)) (a b : Fin k → Fin q) (h : ∀ j, j ∉ s → a j = b j) :
    (ballCell R q a).card ≤ (ballCell R q b).card + s.card * (2*R+1)^(k-1) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have he : a = b := funext fun j => h j (by simp)
    simp [he]
  | @insert i s hi ih =>
    let c := Function.update a i (b i)
    have hstep := ballCellStepW R hq a c i (fun j hj => by
      simp [c, Function.update_of_ne hj])
    have hrest : ∀ j, j ∉ s → c j = b j := by
      intro j hj
      by_cases he : j = i
      · subst j
        simp [c]
      · simpa [c, Function.update_of_ne he] using h j (by simp [he, hj])
    have hh := ih c b hrest
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    omega

theorem ball_residue_count_le (k R q : ℕ) (_hk : 0 < k) (hq : 0 < q)
    (a b : Fin k → Fin q) :
    |(((ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (a i : ℤ))).card : ℤ) -
      (((ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (b i : ℤ))).card : ℤ)| ≤
      (k : ℤ) * ((q : ℤ)-1) * (2*(R : ℤ)+1)^(k-1) := by
  classical
  change |((ballCell R q a).card : ℤ) - (ballCell R q b).card| ≤ _
  by_cases hq1 : q = 1
  · subst q
    have he : a = b := Subsingleton.elim _ _
    simp [he]
  have h1q : (1 : ℤ) ≤ (q : ℤ)-1 := by omega
  have dirs (u v : Fin k → Fin q) :
      ((ballCell R q u).card : ℤ) ≤ (ballCell R q v).card +
        (k : ℤ) * (2*(R : ℤ)+1)^(k-1) := by
    have hh := ballCellManyW R hq Finset.univ u v (fun _ ht => (ht (Finset.mem_univ _)).elim)
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    exact_mod_cast hh
  have hlarge : (k : ℤ) * (2*(R : ℤ)+1)^(k-1) ≤
      (k : ℤ) * ((q : ℤ)-1) * (2*(R : ℤ)+1)^(k-1) := by
    have hh := mul_le_mul_of_nonneg_left h1q (show 0 ≤ (k : ℤ) by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa using hh) (by positivity)
  have hab := dirs a b
  have hba := dirs b a
  exact abs_le.mpr ⟨by omega, by omega⟩

end OMA.S_mo_259626

open scoped BigOperators
namespace MathFleet.W28.PolynomialDistribution

theorem rect_upper {ι : Type*} (s t : Finset ι) (c : ι → ℤ) (D : ℤ)
    (hc : ∀ i j, |c i - c j| ≤ D) :
    (t.card : ℤ) * (∑ i ∈ s, c i) - (s.card : ℤ) * (∑ j ∈ t, c j)
      ≤ (s.card : ℤ) * (t.card : ℤ) * D := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, (c i - c j) := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ t, D := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (abs_le.mp (hc i j)).2
    _ = _ := by simp [mul_assoc]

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
    simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_add_card_compl G
  have hqpow : (G.card : ℤ) + Gᶜ.card = (q : ℤ)^k := by exact_mod_cast hcount
  have hcomp : Gᶜ.card = q^k - G.card := by omega
  have hb := discr_of_split G Gᶜ c D hD hc
  rw [hqpow, hall, hgood, hcomp] at hb
  simpa only [D, mul_assoc] using hb

end MathFleet.W28.PolynomialDistribution

/-!
Formalization of the Chinese remainder argument for value gaps posted by
@RGerhardt-Pressmind on the Left to Solve page for MathOverflow 259626.
-/
namespace MathFleet.W28.PolynomialGaps

private theorem primesAbove (b : ℕ) :
    ∃ P : ℕ → ℕ, StrictMono P ∧
      ∀ i, b < P i ∧ (P i).Prime ∧ P i % 4 = 3 := by
  classical
  choose step hgt hprime hmod using fun t : ℕ =>
    Nat.forall_exists_prime_gt_and_modEq t (q := 4) (a := 3) (by decide) (by decide)
  let P : ℕ → ℕ := Nat.rec (step b) (fun _ prev => step prev)
  have hmono : StrictMono P := strictMono_nat_of_lt_succ (fun i => hgt (P i))
  refine ⟨P, hmono, fun i => ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le (show b < P 0 from hgt b) (hmono.monotone (Nat.zero_le i))
  · cases i with
    | zero => exact ⟨hprime b, hmod b⟩
    | succ j => exact ⟨hprime (P j), hmod (P j)⟩

private theorem excludeSum {n p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (hr : Nat.ModEq (p ^ 2) n p) : ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ n :=
    (hr.dvd_iff (show p ∣ p ^ 2 by simp [pow_two])).mpr (dvd_refl p)
  have hnd : ¬ p ^ 2 ∣ n := by
    intro hh
    have hsmall := Nat.le_of_dvd hp.pos ((hr.dvd_iff (dvd_refl (p ^ 2))).mp hh)
    have hlarge : p < p ^ 2 := by
      simpa [pow_two] using (Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos)
    omega
  have hn : n ≠ 0 := by
    rintro rfl
    exact hnd (dvd_zero _)
  have hone : 1 ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le (p := p) (n := 1) hn).mp (by simpa using hd)
  have htwo : ¬ 2 ≤ padicValNat p n := fun h =>
    hnd ((padicValNat_dvd_iff_le (p := p) (n := 2) hn).mpr h)
  intro hsum
  obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.mp hsum p (hp.mem_primeFactors hd hn) hmod
  omega

theorem valueGaps : OMA.S_mo_259626.ValueGaps := by
  classical
  intro L B
  obtain ⟨P, hmono, hP⟩ := primesAbove (B + L)
  let s : Fin L → ℕ := fun i => P i.val ^ 2
  let a : Fin L → ℕ := fun i => P i.val - (B + i.val)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s Finset.univ
    (by
      intro i _
      exact pow_ne_zero _ (hP i.val).2.1.ne_zero)
    (by
      intro i _ j _ hij
      exact Nat.coprime_pow_primes 2 2 (hP i.val).2.1 (hP j.val).2.1
        (fun e => hij (Fin.ext (hmono.injective e))))
  refine ⟨B + k, by omega, ?_⟩
  intro i x y heq
  have hle : B + i.val ≤ P i.val := by
    have hb := (hP i.val).1
    have hi := i.isLt
    omega
  have hr := Nat.ModEq.add_right (B + i.val) (hk i (Finset.mem_univ i))
  change Nat.ModEq (P i.val ^ 2) (k + (B + i.val))
    (P i.val - (B + i.val) + (B + i.val)) at hr
  rw [Nat.sub_add_cancel hle] at hr
  have hres : Nat.ModEq (P i.val ^ 2) (B + k + i.val) (P i.val) := by
    rwa [show B + k + i.val = k + (B + i.val) by omega]
  apply excludeSum (hP i.val).2.1 (hP i.val).2.2 hres
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have hcast : ((B + k + i.val : ℕ) : ℤ) =
      (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 := by
    simp only [Nat.cast_add, Int.natAbs_sq]
    push_cast at heq
    linarith
  exact_mod_cast hcast

end MathFleet.W28.PolynomialGaps

theorem OMA.solution : type_of% @OMA.S_mo_259626.main := by
  exact ⟨MathFleet.W28.PolynomialDistribution.localBound_of_residue_discrepancy
    OMA.S_mo_259626.ball_residue_count_le,
    MathFleet.W28.PolynomialGaps.valueGaps⟩
