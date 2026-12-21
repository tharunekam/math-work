import OffsetDivisors
import ElementaryNonresidues

/-! Density zero for the exceptional first denominators at the fixed offset 19.
The quantitative hypotheses below concern only finite sets of ordinary primes. -/

namespace Sierpinski.FixedOffsetDensity

open ElementaryNonresidues OffsetDivisors

private theorem usable (q : ℕ) (h : badPrime q) : (q : ZMod 19)^9 = -1 := by
  have table : ∀ z : ZMod 19, squareClass z.val=false → z^9 = -1 := by decide +kernel
  apply table
  simpa only [good,ZMod.val_natCast] using h.2

/-- Uniformly large finite reciprocal sums remain after any initial cutoff. -/
theorem large_reciprocal_set (K : ℕ) (R : ℝ) :
    ∃ s : Finset ℕ, (∀ q ∈ s, K<q ∧ badPrime q) ∧ R < ∑ q ∈ s, (1 : ℝ)/q := by
  classical
  by_contra! H
  apply not_summable_bad_prime_reciprocals
  let f := fun q : ℕ => if badPrime q then (1 : ℝ)/q else 0
  have hf : 0≤f := fun q => by dsimp [f]; split <;> positivity
  apply summable_of_sum_le hf (c := (∑ q ∈ Finset.range (K+1), f q)+R)
  intro u
  let t := u.filter fun q => K<q ∧ badPrime q
  have ht : ∑ q ∈ t, (1 : ℝ)/q ≤ R :=
    H t (fun q hq => (Finset.mem_filter.mp hq).2)
  have hcut : u.sum f ≤ ((Finset.range (K+1)).sum f)+t.sum f := by
    calc
      u.sum f = (u.filter (fun q => K<q)).sum f+(u.filter (fun q => ¬K<q)).sum f :=
        (Finset.sum_filter_add_sum_filter_not u (fun q => K<q) f).symm
      _ ≤ t.sum f+(Finset.range (K+1)).sum f := by
        apply add_le_add
        · apply le_of_eq
          simp only [t,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro q hq
          by_cases h : K<q <;> by_cases b : badPrime q <;> simp [t,f,h,b]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
          · exact fun q _ _ => hf q
      _ = _ := add_comm _ _
  have eqt : t.sum f=∑ q ∈ t, (1 : ℝ)/q :=
    Finset.sum_congr rfl fun q hq => if_pos (Finset.mem_filter.mp hq).2.2
  change u.sum f ≤ _
  linarith

private theorem product_dvd {ι : Type*} [DecidableEq ι] {x : ℕ} (s : Finset ι)
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (hd : ∀ i, q i ∣ x) : (∏ i ∈ s, q i) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hcop : (q i).Coprime (s.prod q) := Nat.coprime_prod_right_iff.mpr (by
      intro j hj
      apply (Nat.coprime_primes (hq i) (hq j)).mpr
      intro e
      apply h
      simpa only [hi e] using hj)
    rw [Finset.prod_insert h]
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i) ih

/-- Meeting each of nine disjoint sets of nonresidue primes produces an actual
pair of divisors, not just an abstract congruence among formal variables. -/
theorem nine_groups {x : ℕ} (S : Fin 9 → Finset ℕ)
    (hbad : ∀ i, ∀ q ∈ S i, badPrime q)
    (hdis : ∀ i j, i≠j → Disjoint (S i) (S j))
    (meet : ∀ i, ∃ q ∈ S i, q ∣ x) : Opposite 19 x := by
  classical
  choose q hS hd using meet
  have hi : Function.Injective q := by
    intro i j h
    by_contra ne
    exact Finset.disjoint_left.mp (hdis i j ne) (hS i) (by simpa only [h] using hS j)
  let L := List.ofFn q
  have hL : ∀ a ∈ L, ∃ e : ℕ, (a : ZMod 19)^e = -1 := by
    intro a ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    rcases hi with rfl
    exact ⟨9,usable (q i) (hbad i _ (hS i))⟩
  apply opposite_of_factors L hL
  · simpa only [L,List.prod_ofFn] using product_dvd (x := x) Finset.univ q
      (fun i => (hbad i _ (hS i)).1) hi hd
  · simp [L]

/-- A finite prime group with large reciprocal sum has a proportionately
small totient. All numbers are real only in the displayed inequality. -/
theorem totient_bound (s : Finset ℕ) (prime : ∀ q ∈ s, q.Prime) :
    (1+(∑ q ∈ s, (1 : ℝ)/q))*((s.prod id).totient : ℝ) ≤ (s.prod id : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hp := prime q (Finset.mem_insert_self ..)
    have tail : ∀ r ∈ s, r.Prime := fun r hr => prime r (Finset.mem_insert_of_mem hr)
    have hc : q.Coprime (s.prod id) := Nat.coprime_prod_right_iff.mpr (by
      intro r hr
      apply (Nat.coprime_primes hp (tail r hr)).mpr
      intro er
      exact hq (by simpa only [er] using hr))
    let A : ℝ := ∑ r ∈ s, (1 : ℝ)/r
    have hA : 0≤A := by dsimp [A]; positivity
    have hqr : 0<(q : ℝ) := by exact_mod_cast hp.pos
    have ht := ih tail
    have step : (1+(1/(q : ℝ)+A))*((q : ℝ)-1) ≤ (q : ℝ)*(1+A) := by
      have hid : (1+(1/(q : ℝ)+A))*((q : ℝ)-1) =
          (q : ℝ)*(1+A)-(A+1/(q : ℝ)) := by field_simp <;> ring
      rw [hid]
      linarith [one_div_nonneg.mpr hqr.le]
    rw [Finset.sum_insert hq,Finset.prod_insert hq,Nat.totient_mul hc,Nat.totient_prime hp]
    simp only [id_eq,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    calc
      _ = ((1+(1/(q : ℝ)+A))*((q : ℝ)-1))*((s.prod id).totient : ℝ) := by ring
      _ ≤ ((q : ℝ)*(1+A))*((s.prod id).totient : ℝ) :=
        mul_le_mul_of_nonneg_right step (by positivity)
      _ = (q : ℝ)*((1+A)*((s.prod id).totient : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hqr.le

noncomputable def failures (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 0 N).filter (fun n => ¬ Opposite 19 n)

theorem finite_density_bound (S : Fin 9 → Finset ℕ)
    (hbad : ∀ i, ∀ q ∈ S i, badPrime q)
    (hdis : ∀ i j, i≠j → Disjoint (S i) (S j)) (N : ℕ) :
    (failures N).card ≤ ∑ i : Fin 9, ((S i).prod id).totient*(N/(S i).prod id +1) := by
  classical
  let J := fun i : Fin 9 => (Finset.Ico 0 N).filter (fun n => ((S i).prod id).Coprime n)
  have hsubset : failures N ⊆ Finset.univ.biUnion J := by
    intro n hn
    obtain ⟨hnN,hnx⟩ := Finset.mem_filter.mp hn
    by_contra hmiss
    apply hnx
    apply nine_groups S hbad hdis
    intro i
    by_contra! hv
    have hc : ((S i).prod id).Coprime n := Nat.coprime_prod_left_iff.mpr (by
      intro q hq
      exact (hbad i q hq).1.coprime_iff_not_dvd.mpr (hv q hq))
    exact hmiss (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hnN,hc⟩⟩)
  calc
    _ ≤ (Finset.univ.biUnion J).card := Finset.card_le_card hsubset
    _ ≤ ∑ i : Fin 9, (J i).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hp : 0<(S i).prod id := Finset.prod_pos fun q h => (hbad i q h).1.pos
      simpa only [J,zero_add] using Nat.Ico_filter_coprime_le 0 N hp.ne'

/-- Arbitrarily many disjoint groups can each have an arbitrarily large
reciprocal sum, with every prime above the prescribed initial cutoff. -/
theorem disjoint_large_groups (n : ℕ) (R : ℝ) : ∀ K : ℕ,
    ∃ S : Fin n → Finset ℕ,
      (∀ i, (∀ q ∈ S i, K<q ∧ badPrime q) ∧ R< ∑ q ∈ S i, (1 : ℝ)/q) ∧
      ∀ i j, i≠j → Disjoint (S i) (S j) := by
  classical
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro K
    obtain ⟨s,hs,hsum⟩ := large_reciprocal_set K R
    let L := max K (s.sup id)
    obtain ⟨S,goodS,disS⟩ := ih L
    have sep (i : Fin n) : Disjoint s (S i) := by
      apply Finset.disjoint_left.mpr
      intro q hq hg
      have hlow : q≤L := (Finset.le_sup (f := id) hq).trans (le_max_right _ _)
      exact (Nat.not_lt_of_ge hlow) ((goodS i).1 q hg).1
    refine ⟨Fin.cases s S,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hs,hsum⟩
      | succ i =>
        refine ⟨?_,(goodS i).2⟩
        intro q hq
        obtain ⟨hl,hh⟩ := (goodS i).1 q hq
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hl,hh⟩
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => exact sep j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (sep i).symm
        | succ j => exact disS i j (fun h => ne (congrArg Fin.succ h))

/-- Almost every natural x has two divisors whose sum is divisible by 19.
The proof uses no Dirichlet theorem or prime number theorem. -/
theorem density_zero (eps : ℝ) (heps : 0<eps) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ((failures N).card : ℝ) ≤ eps*N := by
  classical
  obtain ⟨S,hS,disS⟩ := disjoint_large_groups 9 (18/eps) 0
  let B := fun i : Fin 9 => (S i).prod id
  let F := fun i : Fin 9 => (B i).totient
  let W : ℝ := ∑ i : Fin 9, (F i : ℝ)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (2*W/eps)
  refine ⟨N₀,?_⟩
  intro N hN
  have hWN : 2*W ≤ eps*N := by
    have hnR : (N₀ : ℝ)≤N := by exact_mod_cast hN
    have hn := (div_lt_iff₀ heps).mp (h₀.trans_le hnR)
    linarith
  have bound := finite_density_bound S (fun i q h => ((hS i).1 q h).2) disS N
  have realbound : ((failures N).card : ℝ) ≤ ∑ i : Fin 9, ((F i*(N/B i+1) : ℕ) : ℝ) := by
    exact_mod_cast bound
  have per (i : Fin 9) : ((F i*(N/B i+1) : ℕ) : ℝ) ≤ (eps/18)*N+F i := by
    have rt := totient_bound (S i) (fun q h => ((hS i).1 q h).2.1)
    have rsum := (hS i).2
    have rs : (18/eps)*(F i : ℝ) ≤ B i := by
      refine le_trans (mul_le_mul_of_nonneg_right (show 18/eps ≤ 1+∑ q ∈ S i,(1:ℝ)/q by linarith)
        (show 0≤(F i : ℝ) by positivity)) rt
    have scaled : 18*(F i : ℝ) ≤ eps*(B i : ℝ) := by
      calc
        _ = eps*((18/eps)*(F i : ℝ)) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left rs heps.le
    have hd : ((N/B i : ℕ) : ℝ)*(B i : ℝ) ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N (B i)
    have ht := mul_le_mul_of_nonneg_right scaled (show 0≤((N/B i : ℕ) : ℝ) by positivity)
    have hv := mul_le_mul_of_nonneg_left hd heps.le
    push_cast
    nlinarith only [ht,hv]
  have hs : (∑ i : Fin 9, ((F i*(N/B i+1) : ℕ) : ℝ)) ≤
      ∑ i : Fin 9, ((eps/18)*N+(F i : ℝ)) :=
    Finset.sum_le_sum fun i _ => per i
  have eqsum : (∑ i : Fin 9, ((eps/18)*N+(F i : ℝ))) = 9*((eps/18)*N)+W := by
    simp [W,Finset.sum_add_distrib]
  rw [eqsum] at hs
  linarith

/-- The same witness predicate as the canonical Sierpinski R2.H2 conclusion. -/
def boundedDivisors (p : ℕ) : Prop :=
  ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ,
    a∣x ∧ b∣x ∧ ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b)

noncomputable def denominatorFailures (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 0 N).filter (fun p => 10≤p ∧ p%5=1 ∧ ¬boundedDivisors p)

theorem denominator_bound (N : ℕ) :
    (denominatorFailures N).card ≤ (failures (N+20)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p => (p+19)/5)
  · intro p hp
    obtain ⟨hpN,hlo,hmod,hno⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hpN⟩ := Finset.mem_Ico.mp hpN
    have heq : p+19=5*((p+19)/5) := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,?_⟩
    intro hop
    obtain ⟨a,b,ha,hb,hab⟩ := hop
    apply hno
    have hoff : 5*((p+19)/5)-p=19 := by omega
    exact ⟨(p+19)/5,by omega,by omega,a,b,ha,hb,Or.inl (by simpa only [hoff] using hab)⟩
  · intro p hp q hq he
    have hpm := (Finset.mem_filter.mp hp).2.2.1
    have hqm := (Finset.mem_filter.mp hq).2.2.1
    change (p+19)/5=(q+19)/5 at he
    omega

/-- Quantified natural density zero for the actual bounded-divisor conclusion
over every denominator p=1 (mod 5), uniformly after deleting finitely many p. -/
theorem bounded_divisors_density_one (eps : ℝ) (heps : 0<eps) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ((denominatorFailures N).card : ℝ) ≤ eps*N := by
  obtain ⟨K,hK⟩ := density_zero (eps/2) (by positivity)
  refine ⟨max K 20,?_⟩
  intro N hN
  have hn : 20≤N := (le_max_right _ _).trans hN
  have hl : K≤N+20 := by have := (le_max_left K 20).trans hN; omega
  have hr : (20 : ℝ)≤N := by exact_mod_cast hn
  have hc : ((denominatorFailures N).card : ℝ) ≤ (failures (N+20)).card := by
    exact_mod_cast denominator_bound N
  have hk := hK (N+20) hl
  push_cast at hk
  nlinarith only [hc,hk,mul_nonneg heps.le (sub_nonneg.mpr hr)]

/-- The binary Egyptian-fraction equation at numerator m. -/
def binary (m x : ℕ) : Prop :=
  ∃ y z : ℕ, 0<y ∧ 0<z ∧ m*y*z=x*(y+z)

/-- Opposite factors directly exhibit the two denominators; no gcd assumption
is needed in this direction. -/
theorem binary_of_opposite {m x : ℕ} (hx : 0<x) (h : Opposite m x) :
    binary m x := by
  obtain ⟨a,b,⟨u,hu⟩,⟨v,hv⟩,⟨t,ht⟩⟩ := h
  have ha : 0<a := by
    by_contra! hn
    have hz : a=0 := by omega
    simp [hz] at hu
    omega
  have hup : 0<u := by
    by_contra! hn
    have hz : u=0 := by omega
    simp [hz] at hu
    omega
  have hvp : 0<v := by
    by_contra! hn
    have hz : v=0 := by omega
    simp [hz] at hv
    omega
  have htp : 0<t := by
    by_contra! hn
    have hz : t=0 := by omega
    simp [hz] at ht
    omega
  refine ⟨t*u,t*v,Nat.mul_pos htp hup,Nat.mul_pos htp hvp,?_⟩
  calc
    m*(t*u)*(t*v) = (m*t)*(t*u*v) := by ring
    _ = (a+b)*(t*u*v) := by rw [ht]
    _ = (a*u)*(t*v)+(b*v)*(t*u) := by ring
    _ = x*(t*u+t*v) := by rw [←hu,←hv]; ring

/-- The converse in Huang--Vaughan, Lemma 2.2, expressed using the divisor
predicate used in the formal density proof. -/
theorem opposite_of_binary {m x : ℕ} (hc : m.Coprime x) (h : binary m x) :
    Opposite m x := by
  obtain ⟨y,z,_,hz,heq⟩ := h
  let g := y.gcd z
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hz
  obtain ⟨u,v,cop,hu,hv⟩ := Nat.exists_coprime y z
  change y=u*g at hu
  change z=v*g at hv
  have eq : m*g*u*v=x*(u+v) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*(m*g*u*v) = m*y*z := by rw [hu,hv]; ring
      _ = x*(y+z) := heq
      _ = g*(x*(u+v)) := by rw [hu,hv]; ring
  have du : u∣x*u+x*v := by
    rw [←Nat.mul_add,←eq]
    exact ⟨m*g*v,by ring⟩
  have dv : v∣x*u+x*v := by
    rw [←Nat.mul_add,←eq]
    exact ⟨m*g*u,by ring⟩
  have ux : u∣x := cop.dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_right (dvd_mul_left u x)).mpr du)
  have vx : v∣x := cop.symm.dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (dvd_mul_left v x)).mpr dv)
  refine ⟨u,v,ux,vx,hc.dvd_of_dvd_mul_left ?_⟩
  exact ⟨g*u*v,by rw [←eq]; ring⟩

theorem opposite19_iff_binary {x : ℕ} (hx : 0<x) : Opposite 19 x ↔ binary 19 x := by
  refine ⟨binary_of_opposite hx,?_⟩
  intro h
  by_cases hd : 19∣x
  · exact ⟨19,19,hd,hd,by decide⟩
  · exact opposite_of_binary ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hd) h


end Sierpinski.FixedOffsetDensity
