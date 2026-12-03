import Common
import RecordTools

/-! Converts a strict record in the original OEIS definition to a record among
lists of exponents on the successive primes. The closed count and the
rearrangement inequality are credited to xor2k, canonical PR 113447. -/
namespace A379773
open OMA.S_oeis_a379773 RecordTools

private def bases (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => prime i :: bases (i+1) n

@[simp] private lemma bases_len (i n : ℕ) : (bases i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bases, ih]

private lemma bases_get (i n j : ℕ) (h : j < (bases i n).length) :
    (bases i n)[j] = prime (i+j) := by
  induction n generalizing i j with
  | zero => simp at h
  | succ n ih =>
    cases j with
    | zero => simp [bases]
    | succ j =>
      simp only [bases, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

private lemma bases_prime (i n p : ℕ) (hp : p ∈ bases i n) : p.Prime := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  rw [bases_get, prime_eq_nth]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma bases_nodup (i n : ℕ) : (bases i n).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro x y h
  simp only [bases_get, prime_eq_nth] at h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  apply Fin.ext
  omega

private lemma value_zip (i : ℕ) (es : List ℕ) :
    valueFrom i es = zipPow (bases i es.length) es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp [valueFrom, bases, zipPow, ih, List.length_cons]

private lemma value_props {L : List ℕ} (he1 : ∀ e ∈ L, 1 ≤ e) :
    0 < value L ∧ (value L).primeFactors = (bases 0 L.length).toFinset ∧
      count (value L) = score L ∧
      ∀ i (hi : i < L.length), (value L).factorization (prime i) = L[i] := by
  change 0 < valueFrom 0 L ∧ _
  change 0 < valueFrom 0 L ∧ (valueFrom 0 L).primeFactors = _ ∧
    count (valueFrom 0 L) = _ ∧ ∀ i (hi : i < L.length), (valueFrom 0 L).factorization _ = _
  rw [value_zip]
  let ps := bases 0 L.length
  have hnd := bases_nodup 0 L.length
  obtain ⟨hpos, hpf, hfac⟩ := zipPow_factorization_props ps L hnd
    (bases_prime 0 L.length) (bases_len ..) he1
  refine ⟨hpos, hpf, ?_, ?_⟩
  · apply count_eq_formulaCount hpos
    have hp : (zipPow ps L).primeFactors.toList.Perm ps := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr
      intro x
      rw [Finset.mem_toList, hpf, List.mem_toFinset]
    have hmap : ps.map (zipPow ps L).factorization = L := by
      refine List.ext_getElem (by simp [ps]) (fun i h1 h2 => ?_)
      simp only [List.getElem_map]
      apply hfac
    rw [← hmap] at ⊢
    convert (hp.map (zipPow ps L).factorization).symm using 1
    rw [hmap]
  · intro i hi
    have h := hfac i (by simpa [ps] using hi)
    simpa [ps, bases_get] using h

theorem value_admissible {L : List ℕ} (h : Admissible L) :
    InA378767 (value L) ∧ count (value L) = score L := by
  obtain ⟨hlen,hpos,hcube⟩ := h
  obtain ⟨hv,hpf,hscore,hfac⟩ := value_props hpos
  refine ⟨⟨?_, ?_⟩, hscore⟩
  · intro hpow
    obtain ⟨p,m,hp,hm,hpm⟩ := hpow
    have hsingle : (value L).primeFactors = {p} := by
      rw [← hpm, Nat.primeFactors_pow p (Nat.ne_of_gt hm), (Nat.prime_iff.mpr hp).primeFactors]
    have hcard := congrArg Finset.card hpf
    rw [hsingle, Finset.card_singleton, List.toFinset_card_of_nodup (bases_nodup ..), bases_len] at hcard
    omega
  · obtain ⟨e,he,he3⟩ := hcube
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have hp : (prime i).Prime := by rw [prime_eq_nth]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    refine ⟨prime i, hp.one_lt, (hp.pow_dvd_iff_le_factorization hv.ne').mpr ?_⟩
    rwa [hfac i hi]

private lemma prime_le_at {ps : List ℕ} (hpw : ps.Pairwise (· < ·))
    (hpr : ∀ p ∈ ps, p.Prime) (i : ℕ) (hi : i < ps.length) : prime i ≤ ps[i] := by
  rw [prime_eq_nth]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime i).2 ⟨hpr _ (List.getElem_mem ..), ?_⟩
    intro j hj
    exact lt_of_le_of_lt (ih j hj (by omega))
      ((List.pairwise_iff_getElem.mp hpw) j i (by omega) hi hj)

private theorem canonical_record {k : ℕ} (hk : 0 < k) (hr : IsRecord k) :
    ∃ L : List ℕ, Admissible L ∧ L.Pairwise (· ≥ ·) ∧ value L = k ∧ count k = score L := by
  have hA := hr.1
  let ps := k.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hps_nd : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hps_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hps_lt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hps_le ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hps_le i j hi hj hij) (fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hps_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  let es := ps.map k.factorization
  have : Std.Total (fun a b : ℕ => a ≥ b) := ⟨fun a b => Nat.le_total b a⟩
  have : IsTrans ℕ (fun a b : ℕ => a ≥ b) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  let L := es.insertionSort (· ≥ ·)
  have hL_perm : L.Perm es := List.perm_insertionSort (· ≥ ·) es
  have hL_pw : L.Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) es
  have hL_len : L.length = k.primeFactors.card := by
    rw [hL_perm.length_eq, List.length_map, hps_len]
  have hL_ge1 : ∀ e ∈ L, 1 ≤ e := by
    intro e he
    have he' : e ∈ es := hL_perm.subset he
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    have hp_k : p ∈ k.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_k)
  have hL_ge3_ex : ∃ e ∈ L, 3 ≤ e := by
    rcases hA.2 with ⟨m, hm1, hm_dvd⟩
    obtain ⟨p, hp_pr, hp_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp3_dvd : p ^ 3 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hp_m 3) hm_dvd
    have hp_fac : 3 ≤ k.factorization p := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (Nat.ne_of_gt hk)).mp hp3_dvd
      exact this
    have hp_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by omega)) hp3_dvd, Nat.ne_of_gt hk⟩
    have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp_k
    exact ⟨k.factorization p, hL_perm.symm.subset (List.mem_map_of_mem hp_ps), hp_fac⟩
  have hL_len2 : 2 ≤ L.length := by
    by_contra hlt2
    push Not at hlt2
    have hcard_le1 : k.primeFactors.card ≤ 1 := by omega
    rcases hL_ge3_ex with ⟨e0, he0_mem, _⟩
    have hL_ne : L ≠ [] := List.ne_nil_of_mem he0_mem
    have hcard_pos : 0 < k.primeFactors.card := by
      have := List.length_pos_of_ne_nil hL_ne; omega
    have hcard_eq1 : k.primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hp_mem : p ∈ k.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hk_eq : k = p ^ k.factorization p := by
      have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
      rw [Finsupp.prod] at hfac_prod
      change ∏ q ∈ k.primeFactors, q ^ k.factorization q = k at hfac_prod
      rw [hp_eq, Finset.prod_singleton] at hfac_prod
      exact hfac_prod.symm
    have hfac_pos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    exact hA.1 ⟨p, k.factorization p, hp_pr.prime, hfac_pos, hk_eq.symm⟩
  have _hL_head3 : 3 ≤ L.head! := by
    rcases L with _ | ⟨a, as⟩
    · simp at hL_len2
    · simp only [List.head!_cons]
      rcases hL_ge3_ex with ⟨e, he, h3e⟩
      rcases List.mem_cons.mp he with rfl | he_as
      · exact h3e
      · have := (List.pairwise_cons.mp hL_pw).1 e he_as
        omega
  have hzip_k : zipPow ps es = k := by
    have hzw : List.zipWith (· ^ ·) ps es = ps.map (fun p => p ^ k.factorization p) := by
      refine List.ext_getElem (by simp [es]) (fun i h1 h2 => ?_)
      simp [es]
    unfold zipPow
    rw [hzw]
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    rw [(hperm_to.map (fun p => p ^ k.factorization p)).prod_eq]
    have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
    rw [Finsupp.prod] at hfac_prod
    simpa using hfac_prod
  have heval_le : value L ≤ k := by
    have h1 : zipPow (bases 0 L.length) L ≤ zipPow ps L := by
      apply list_prod_le_prod_of_le (by simp [hps_len,hL_len])
      intro i hi1 hi2
      simp only [List.getElem_zipWith]
      have hi : i < ps.length := by simp at hi2; omega
      simpa [bases_get] using Nat.pow_le_pow_left (prime_le_at hps_lt hps_pr i hi) _
    have h2 := zipPow_insertionSort_le es ps hps_le (by simp [es])
    change valueFrom 0 L ≤ k
    rw [value_zip]
    exact h1.trans (h2.trans hzip_k.le)
  have hcount_k : count k = formulaCount L := by
    refine count_eq_formulaCount hk ?_
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hL_perm.trans (hperm_to.map k.factorization)
  have had : Admissible L := ⟨hL_len2,hL_ge1,hL_ge3_ex⟩
  have hv := value_admissible had
  have heq : value L = k := by
    apply le_antisymm heval_le
    by_contra! hlt
    have hbad := hr.2 _ hlt hv.1
    change count k = score L at hcount_k
    omega
  exact ⟨L,had,hL_pw,heq,hcount_k⟩

private lemma powerful_of_exponents {L : List ℕ} (he : ∀ e ∈ L, 2 ≤ e)
    {k : ℕ} (hb : 1 < k) (hA : InA378767 k) (hk : value L = k) : InA286708 k := by
  obtain ⟨hv,hpf,_,hfac⟩ := value_props (L:=L) (fun e h => (he e h).trans' (by decide : 1 ≤ 2))
  refine ⟨hb, hA.1, ?_⟩
  intro p hp hpk
  rw [← hk] at hpk ⊢
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpk,hv.ne'⟩
  rw [hpf,List.mem_toFinset] at hmem
  obtain ⟨j,hj,hp'⟩ := List.mem_iff_getElem.mp hmem
  rw [bases_get,Nat.zero_add] at hp'
  have hlen : j < L.length := by simpa using hj
  apply (hp.pow_dvd_iff_le_factorization hv.ne').mpr
  rw [← hp', hfac j hlen]
  exact he _ (List.getElem_mem ..)

private lemma score_singleton {E : List ℕ} (h1 : 1 ∈ E) :
    score (E ++ [1]) = score E := by
  have ha : 0 ∈ E.map (· - 1) := by
    exact List.mem_map.mpr ⟨1,h1,rfl⟩
  have hb : 0 ∈ E.map (· / 2) := by
    exact List.mem_map.mpr ⟨1,h1,rfl⟩
  have hz₁ : (E.map (· - 1)).prod = 0 := List.prod_eq_zero ha
  have hz₂ : (E.map (· / 2)).prod = 0 := List.prod_eq_zero hb
  simp [score,hz₁,hz₂]

private lemma value_append_one (i : ℕ) (E : List ℕ) :
    valueFrom i (E ++ [1]) = valueFrom i E * prime (i+E.length) := by
  induction E generalizing i with
  | nil => simp [valueFrom]
  | cons e es ih =>
    simp only [List.cons_append,valueFrom,ih,List.length_cons]
    rw [show i + 1 + es.length = i + (es.length + 1) by omega, mul_assoc]

theorem source_counterexample (k : ℕ) (hb : 293388480000 < k)
    (hr : IsRecord k) (hn : ¬ InA286708 k) :
    ∃ es : List ℕ, Shape es ∧ value (es ++ [1]) = k ∧ ¬ Dominated es := by
  obtain ⟨L,had,hs,hval,hscore⟩ := canonical_record (by omega : 0 < k) hr
  obtain ⟨hl,hp,hex⟩ := had
  obtain ⟨e,he,he3⟩ := hex
  have hne : L ≠ [] := List.ne_nil_of_mem he
  obtain ⟨E,t,rfl⟩ : ∃ E t, L = E ++ [t] :=
    ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hpair := List.pairwise_append.mp hs
  have ht : t = 1 := by
    have hpos := hp t (by simp)
    by_contra h
    apply hn (powerful_of_exponents (L:=E++[t]) (fun e he => ?_) (by omega) hr.1 hval)
    rcases List.mem_append.mp he with h1 | h1
    · have := hpair.2.2 e h1 t (by simp)
      omega
    · simp only [List.mem_singleton] at h1
      omega
  subst t
  have heE : e ∈ E := by simpa [show e ≠ 1 by omega] using he
  have hE : ∀ x ∈ E, 1 ≤ x := fun x hx => hp x (List.mem_append_left _ hx)
  have hno1 : 1 ∉ E := by
    intro hx
    have hlen : 2 ≤ E.length := by
      rcases E with _ | ⟨a,_ | ⟨b,bs⟩⟩
      · simp at hx
      · simp only [List.mem_singleton] at hx heE
        omega
      · simp
    have hgood := value_admissible (L:=E) ⟨hlen,hE,e,heE,he3⟩
    have hpos := (value_props hE).1
    have hlt : value E < k := by
      rw [← hval]
      change valueFrom 0 E < valueFrom 0 (E ++ [1])
      rw [value_append_one,Nat.zero_add]
      exact (Nat.lt_mul_iff_one_lt_right (show 0 < valueFrom 0 E from hpos)).2 (prime_prime E.length).one_lt
    have hbad := hr.2 _ hlt hgood.1
    rw [hscore, score_singleton hx, hgood.2] at hbad
    omega
  refine ⟨E, ⟨hpair.1, fun x hx => ?_, e,heE,he3⟩, hval, ?_⟩
  · have h1 := hE x hx
    have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  · rintro ⟨v,hv,hlt,hsc⟩
    have hgood := value_admissible hv
    rw [hval] at hlt
    have hbad := hr.2 _ hlt hgood.1
    rw [hscore,hgood.2] at hbad
    omega

end A379773
