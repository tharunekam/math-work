import OMAStatements.S_mo_259626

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
