import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Tactic.Eval
/-!
# The 43-present branch after removing 103

@mkahugu authored the multiplicity-aware BudgetWalk extension used below, in the earlier
least-prime-61 PR #189952, Git blob dc17feb9664e32de6dad04ab3145f37de8cc8087. The original
squarefree engine is @kunyoungparkk's accepted work, blob bdf744946c13d14286c669c21d63d893bddc930e.
@tnr00071 separately filed the original least-prime-61 case in #187608. The reduction to this
distinct 43-present state is @mkahugu's, using the cancellation arising from @jaredsaintaubin
and @sobrien032. The complete search, divisibility witnesses, 256-bit price tables, group trees
and closing bridge for this new state are @tharunekam's. The authors' historical description
of the earlier 61 application is reproduced below.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2
-- Credit: @mkahugu
-- BudgetWalk engine adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean by @kunyoungparkk
/-! H3 asks that no set of primes above 61 (other than 137 and 547) meets the ledger with odd
reserves 3, 3, 11, 13, 37 and 61 (product 2904759) while its ratio lies just below
3*2904759/2^23. That is a start state of the dyadic least-prime walk of the H4 step, except that
the reserve 3 occurs twice. The engine is changed here so that reserves form a list with
multiplicity: `Feasible` no longer asks for distinct reserves; the valuation budget of a prime is
its multiplicity (`listFactor`, `listBudget`, which replaces H4's `factorBudget`); the path and
tail estimates bound the paths that end at a reserve fiber by fiber (`fiberCard`, `tailEstimate`,
`ratio_bound`, `roots_bound`); residual reserves remove one copy at a time and agree with a split up
to permutation (`remains`, `rest`, `Dead.perm`), with matching edits in `next_state` and
`next_dyadic`; a board lists its reserves with multiplicity (`make`) and each state checks that its
reserves fit (`mask_cover`, `BoardSound.cover`, `audit`, `accepts`, `accepts_sound`); rebate pairs
use only reserves of multiplicity one (`oneUse`, `good`, `missing`); and the proposal code
(`gather`, `options`, `arrange`) skips repeated copies and keeps states with a repeated reserve on
boards of their own. The seed hints are packed with `glue` instead of the byte decoder of H4. The
seed rows, jump pages, closure keys and caches below are generated for this start; every table is
checked by the kernel.
The BudgetWalk engine is the work of the H4 authors: it uses hkvst's dyadic exhaustion (#87843),
the path estimates of adammcarter, the six-unit ledger of nocluetoday, the cutoff estimate of
alanaut24, internal-factor priority from ruben-deev (note 348709), the modular Fermat test of
agentcarlosian and the frontier work of aroth01. -/
-- uses note #348709
namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,61,103,137,547}

theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- The exponent of a prime in a product of primes is its multiplicity in the list. -/
theorem listFactor : ∀ (O : List ℕ), (∀ q ∈ O, q.Prime) → ∀ r : ℕ, O.prod.factorization r = O.count r
  | [], _, r => by simp
  | c::cs, pr, r => by
    have pc := pr c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => pr x (List.mem_cons_of_mem _ hx)
    have nz : cs.prod ≠ 0 := List.prod_ne_zero (fun h => (rest 0 h).ne_zero rfl)
    rw [List.prod_cons, Nat.factorization_mul pc.ne_zero nz, Finsupp.add_apply, listFactor cs rest r,
      pc.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : c = r <;> simp [h]
    omega

/-- Primes funded by reserves: a reserve of multiplicity k is the least odd factor of at most k
successors. -/
theorem fiberCard {R V : Finset ℕ} {O : List ℕ} (f : ℕ → ℕ) (sub : V ⊆ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ R → ∑ q ∈ R, (q+1).factorization r ≤ O.count r)
    (hf : ∀ p ∈ V, (f p).Prime ∧ f p ≠ 2 ∧ f p ∉ R ∧ f p ∈ O ∧ f p ∣ p+1) : V.card ≤ O.length := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := O.toFinset)
    (fun p hp => List.mem_toFinset.mpr (hf p hp).2.2.2.1), ← List.sum_toFinset_count_eq_length O]
  apply Finset.sum_le_sum
  intro r _
  rcases (V.filter (fun p => f p = r)).eq_empty_or_nonempty with e | ⟨p0,h0⟩
  · rw [e]; exact Nat.zero_le _
  obtain ⟨m0,e0⟩ := Finset.mem_filter.mp h0
  obtain ⟨hr,h2,nr,_,_⟩ := hf p0 m0
  rw [e0] at hr h2 nr
  calc
    _ = ∑ p ∈ V.filter (fun p => f p = r), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ V.filter (fun p => f p = r), (p+1).factorization r := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨mp,ep⟩ := Finset.mem_filter.mp hp
      exact hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (ep ▸ (hf p mp).2.2.2.2)
    _ ≤ ∑ p ∈ R, (p+1).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := budget r hr h2 nr

/-- Each nonbinary path has an unused prime at its lower end, and a reserve of multiplicity k
serves at most k paths. The remaining roots are Mersenne numbers and are separated by at least a
factor of two. -/
theorem tailEstimate {R : Finset ℕ} {O : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (pr : ∀ q ∈ R, q.Prime) (free : ∀ q ∈ O, q ∉ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ O.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ (g p ∈ R ∨ g p ∈ O) ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∨ g p ∈ O := by
      by_contra h
      rw [not_or] at h
      rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
      omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hin : g p ∈ R) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (fun e => (pr _ hin).ne_one e)
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hin, List.count_eq_zero_of_not_mem (fun h => free _ h hin)] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq h eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ O.length := fiberCard g (fun p hp => inR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,mem,_⟩ := info p (inR hb) hne
      have nr := (Finset.mem_filter.mp hb).2
      exact ⟨hr,h2,nr,mem.resolve_left nr,(hg p).1⟩)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

/-- The ledger bounds the odd valuations of the successors by the multiplicity of each reserve. -/
theorem listBudget {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r := by
  obtain ⟨a,ledger⟩ := s.ledger
  have npos : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (s.primes q hq).1.ne_zero)
  have opos : O.prod ≠ 0 := List.prod_ne_zero (fun h => (s.reserves 0 h).ne_zero rfl)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have two : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have tp : 2^a * O.prod * (∏ q ∈ R,q) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero two opos) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr ledger r
  rw [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero two opos) npos, Finsupp.add_apply,
    Nat.factorization_mul two opos, Finsupp.add_apply, zero, zero_add,
    listFactor O s.reserves r, factorProduct R (fun q hq => (s.primes q hq).1) r] at val
  have same : ∑ i ∈ R, i.succ.factorization r = ∑ q ∈ R, (q+1).factorization r := rfl
  omega

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^256
  let b := B*(2^256+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  have tail := tailEstimate h5 no (fun q h => (s.primes q h).1) s.free (fun r hr h2 => listBudget s hr h2)
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

/-- Each excluded dyadic cell carries one explicit proper factor. -/
def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  (properFactor p (s%1099511627776) || decide (p ∈ hits), s/1099511627776)
theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  simpa [verifyCell,noFactor hp] using ok
def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
namespace JumpBook
def good (n f : Nat) := decide (1<f ∧ f<n) && n%f==0
theorem excludes {n f : Nat} (h : good n f=true) : ¬n.Prime := by
  intro prime
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h.2) with v | v <;> omega
def tests (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,j,z => good (2*j*p-1) (z%2^48) && tests p n (j+1) (z >>> 48)
theorem certified (p : Nat) : ∀ n j z k,tests p n j z=true → j≤k → k<j+n → ¬(2*k*p-1).Prime
  | 0,j,z,k,_,lo,hi => by omega
  | n+1,j,z,k,ok,lo,hi => by
    simp only [tests,Bool.and_eq_true] at ok
    by_cases eq : k=j
    · exact eq ▸ excludes ok.1
    · exact certified p n (j+1) (z >>> 48) k ok.2 (by omega) (by omega)

inductive Tree where
  | nil
  | node (p j : Nat) (factors : Nat) (l r : Tree)
  deriving Lean.ToExpr
def Tree.ok : Tree → Bool
  | .nil => true
  | .node p j fs l r => (1≤j) && tests p (j-1) 1 fs && l.ok && r.ok
def Tree.get (p : Nat) : Tree → Nat
  | .nil => 1
  | .node q j _ l r => if p<q then l.get p else if q<p then r.get p else j
def Safe (p j : Nat) := 1≤j ∧ ∀ k, 1≤k → k<j → ¬(2*k*p-1).Prime
theorem Tree.safe (p : Nat) : ∀ t : Tree,t.ok=true → Safe p (t.get p)
  | .nil,_ => by simp [Safe,Tree.get]; omega
  | .node q j fs l r,h => by
    simp only [Tree.ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.get]
    split
    · exact l.safe p h.1.2
    split
    · exact r.safe p h.2
    have same : p=q := by omega
    subst q
    have pos : 1≤j := of_decide_eq_true h.1.1.1
    exact ⟨pos,fun k low high => certified p (j-1) 1 fs k h.1.1.2 low (by omega)⟩

structure Page where
  tree : Tree
  ok : tree.ok=true
inductive Index where
  | leaf (page : Page)
  | fork (pivot : Nat) (left right : Index)
def Index.get (p : Nat) : Index → Nat
  | .leaf pg => pg.tree.get p
  | .fork q l r => if p<q then l.get p else r.get p
theorem Index.safe (p : Nat) : ∀ t : Index,Safe p (t.get p)
  | .leaf pg => pg.tree.safe _ pg.ok
  | .fork q l r => by simp only [Index.get]; split <;> first | exact l.safe p | exact r.safe p
end JumpBook
namespace Seed
def word : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | fuel+1, s =>
    let b := s%256
    if b<128 then (b,s/256) else
      let tail := word fuel (s/256)
      (b%128+128*tail.1,tail.2)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def modLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | k+1,e,b,a => if e==0 then a else modLoop p k (e/2) (b*b%p) (if e%2==1 then a*b%p else a)
def probable (p : ℕ) : Bool := p==1 || p==2 || p==3 || p==5 ||
  [2,3,5].all (fun a => modLoop p (p.log2+2) (p-1) a 1 == 1)
def rho (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | k+1,a,b =>
    let x := (a*a+1)%p
    let z := (b*b+1)%p
    let y := (z*z+1)%p
    let f := Nat.gcd (max x y-min x y) p
    if f≤1 then rho p k x y else if f<p ∧ f<1099511627776 then some f else none
def baseHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

set_option maxRecDepth 8192 in
def extraJump (p : Nat) : Option Nat := (if p < 89582240618537 then (if p < 6647526979571 then (if p < 1474583068657 then (if p < 472476541379 then (if p < 206132871211 then (if p < 113004554911 then (if p < 47305407223 then (if p < 31104899131 then (if p < 8385723901 then (if p < 4529269379 then (if p == 338104309 then some 11833 else none) else (if p == 4529269379 then some 19289 else none)) else (if p < 8800141241 then (if p == 8385723901 then some 76081 else none) else (if p < 20937800077 then (if p == 8800141241 then some 84137 else none) else (if p == 20937800077 then some 58111 else none)))) else (if p < 41365272973 then (if p < 36565930267 then (if p == 31104899131 then some 103067 else none) else (if p == 36565930267 then some 86783 else none)) else (if p < 44285930309 then (if p == 41365272973 then some 123439 else none) else (if p < 46656838607 then (if p == 44285930309 then some 163433 else none) else (if p == 46656838607 then some 140813 else none))))) else (if p < 67092057847 then (if p < 55733138557 then (if p < 54858985021 then (if p == 47305407223 then some 54251 else none) else (if p == 54858985021 then some 67979 else none)) else (if p < 62209442297 then (if p == 55733138557 then some 179381 else none) else (if p < 64412711029 then (if p == 62209442297 then some 80863 else none) else (if p == 64412711029 then some 187237 else none)))) else (if p < 93868412191 then (if p < 74880723473 then (if p == 67092057847 then some 188719 else none) else (if p < 87490707067 then (if p == 74880723473 then some 222791 else none) else (if p == 87490707067 then some 264221 else none))) else (if p < 104635240387 then (if p == 93868412191 then some 250147 else none) else (if p < 107128667111 then (if p == 104635240387 then some 81359 else none) else (if p == 107128667111 then some 182747 else none)))))) else (if p < 143819704289 then (if p < 124120278311 then (if p < 118486204091 then (if p < 113208360731 then (if p == 113004554911 then some 254777 else none) else (if p == 113208360731 then some 116461 else none)) else (if p < 119158701509 then (if p == 118486204091 then some 293791 else none) else (if p < 122205284407 then (if p == 119158701509 then some 255919 else none) else (if p == 122205284407 then some 153089 else none)))) else (if p < 133300842893 then (if p < 127826658209 then (if p == 124120278311 then some 65053 else none) else (if p < 131216824847 then (if p == 127826658209 then some 109943 else none) else (if p == 131216824847 then some 352399 else none))) else (if p < 134192908957 then (if p == 133300842893 then some 152297 else none) else (if p < 139513681621 then (if p == 134192908957 then some 64633 else none) else (if p == 139513681621 then some 184369 else none))))) else (if p < 179960479339 then (if p < 154618625533 then (if p < 144216936421 then (if p == 143819704289 then some 260269 else none) else (if p == 144216936421 then some 322537 else none)) else (if p < 175442755577 then (if p == 154618625533 then some 83269 else none) else (if p < 179706238477 then (if p == 175442755577 then some 123833 else none) else (if p == 179706238477 then some 204367 else none)))) else (if p < 192534282209 then (if p < 181768206101 then (if p == 179960479339 then some 204013 else none) else (if p < 190655287961 then (if p == 181768206101 then some 240707 else none) else (if p == 190655287961 then some 298631 else none))) else (if p < 196859962457 then (if p == 192534282209 then some 58061 else none) else (if p < 197487481909 then (if p == 196859962457 then some 186283 else none) else (if p == 197487481909 then some 214373 else none))))))) else (if p < 314484323149 then (if p < 248794103801 then (if p < 222901960573 then (if p < 207735092687 then (if p < 206850160157 then (if p == 206132871211 then some 257707 else none) else (if p == 206850160157 then some 172589 else none)) else (if p < 213546116009 then (if p == 207735092687 then some 155707 else none) else (if p < 219422554093 then (if p == 213546116009 then some 336857 else none) else (if p == 219422554093 then some 344543 else none)))) else (if p < 229563405107 then (if p < 224678759141 then (if p == 222901960573 then some 398417 else none) else (if p < 224679564281 then (if p == 224678759141 then some 167861 else none) else (if p == 224679564281 then some 199499 else none))) else (if p < 238470217681 then (if p == 229563405107 then some 141853 else none) else (if p < 241043098343 then (if p == 238470217681 then some 329503 else none) else (if p == 241043098343 then some 186679 else none))))) else (if p < 275394094177 then (if p < 264514830323 then (if p < 260070029617 then (if p == 248794103801 then some 225629 else none) else (if p == 260070029617 then some 96269 else none)) else (if p < 268368341623 then (if p == 264514830323 then some 305401 else none) else (if p < 272655324101 then (if p == 268368341623 then some 456107 else none) else (if p == 272655324101 then some 337973 else none)))) else (if p < 309198225211 then (if p < 306447572947 then (if p == 275394094177 then some 170231 else none) else (if p < 309187117027 then (if p == 306447572947 then some 89009 else none) else (if p == 309187117027 then some 184441 else none))) else (if p < 311614331843 then (if p == 309198225211 then some 161761 else none) else (if p < 313479636419 then (if p == 311614331843 then some 435731 else none) else (if p == 313479636419 then some 270029 else none)))))) else (if p < 393422602219 then (if p < 341701552111 then (if p < 337019697197 then (if p < 316353825049 then (if p == 314484323149 then some 339617 else none) else (if p == 316353825049 then some 224129 else none)) else (if p < 339589404233 then (if p == 337019697197 then some 50849 else none) else (if p < 341676392411 then (if p == 339589404233 then some 537547 else none) else (if p == 341676392411 then some 469969 else none)))) else (if p < 353590103213 then (if p < 349445856241 then (if p == 341701552111 then some 255499 else none) else (if p < 349946987171 then (if p == 349445856241 then some 542939 else none) else (if p == 349946987171 then some 327001 else none))) else (if p < 377943932921 then (if p == 353590103213 then some 251417 else none) else (if p < 382619320309 then (if p == 377943932921 then some 486757 else none) else (if p == 382619320309 then some 202067 else none))))) else (if p < 412291447097 then (if p < 402552520463 then (if p < 402486985213 then (if p == 393422602219 then some 594241 else none) else (if p == 402486985213 then some 564467 else none)) else (if p < 408285516841 then (if p == 402552520463 then some 81671 else none) else (if p < 409899493561 then (if p == 408285516841 then some 191227 else none) else (if p == 409899493561 then some 254941 else none)))) else (if p < 438471570811 then (if p < 414640215019 then (if p == 412291447097 then some 243781 else none) else (if p < 431859744761 then (if p == 414640215019 then some 76471 else none) else (if p == 431859744761 then some 481147 else none))) else (if p < 449260290041 then (if p == 438471570811 then some 163733 else none) else (if p < 467480291273 then (if p == 449260290041 then some 142559 else none) else (if p == 467480291273 then some 424811 else none)))))))) else (if p < 898575058937 then (if p < 658338152047 then (if p < 594391596563 then (if p < 486806762857 then (if p < 473956204411 then (if p < 473950638857 then (if p == 472476541379 then some 95443 else none) else (if p == 473950638857 then some 648653 else none)) else (if p < 476714138729 then (if p == 473956204411 then some 226189 else none) else (if p < 485893293491 then (if p == 476714138729 then some 100673 else none) else (if p == 485893293491 then some 101347 else none)))) else (if p < 539880682069 then (if p < 502162707349 then (if p == 486806762857 then some 385331 else none) else (if p == 502162707349 then some 257947 else none)) else (if p < 557308965089 then (if p == 539880682069 then some 547387 else none) else (if p < 561194036083 then (if p == 557308965089 then some 432067 else none) else (if p == 561194036083 then some 563099 else none))))) else (if p < 623227469771 then (if p < 616449416423 then (if p < 613566203791 then (if p == 594391596563 then some 272813 else none) else (if p == 613566203791 then some 397519 else none)) else (if p < 622058183489 then (if p == 616449416423 then some 395111 else none) else (if p < 623205605381 then (if p == 622058183489 then some 246391 else none) else (if p == 623205605381 then some 88513 else none)))) else (if p < 641574241747 then (if p < 627018498013 then (if p == 623227469771 then some 637447 else none) else (if p < 631964065783 then (if p == 627018498013 then some 138563 else none) else (if p == 631964065783 then some 791797 else none))) else (if p < 644240244691 then (if p == 641574241747 then some 636809 else none) else (if p < 647857426343 then (if p == 644240244691 then some 572573 else none) else (if p == 647857426343 then some 151201 else none)))))) else (if p < 767054274859 then (if p < 722486214841 then (if p < 670920867829 then (if p < 670798314859 then (if p == 658338152047 then some 538841 else none) else (if p == 670798314859 then some 616003 else none)) else (if p < 699826655201 then (if p == 670920867829 then some 633649 else none) else (if p < 707943002093 then (if p == 699826655201 then some 462073 else none) else (if p == 707943002093 then some 730669 else none)))) else (if p < 743083177219 then (if p < 726979721893 then (if p == 722486214841 then some 146647 else none) else (if p < 732247162921 then (if p == 726979721893 then some 50093 else none) else (if p == 732247162921 then some 407153 else none))) else (if p < 744059265991 then (if p == 743083177219 then some 477863 else none) else (if p < 756877716733 then (if p == 744059265991 then some 220411 else none) else (if p == 756877716733 then some 414487 else none))))) else (if p < 829426812913 then (if p < 784986406873 then (if p < 783595416859 then (if p == 767054274859 then some 472393 else none) else (if p == 783595416859 then some 89819 else none)) else (if p < 797957947343 then (if p == 784986406873 then some 340477 else none) else (if p < 805020100151 then (if p == 797957947343 then some 340577 else none) else (if p == 805020100151 then some 311279 else none)))) else (if p < 843599527891 then (if p < 830922424603 then (if p == 829426812913 then some 722333 else none) else (if p < 839730158297 then (if p == 830922424603 then some 619033 else none) else (if p == 839730158297 then some 300667 else none))) else (if p < 863810468683 then (if p == 843599527891 then some 627491 else none) else (if p < 891651784487 then (if p == 863810468683 then some 862397 else none) else (if p == 891651784487 then some 659843 else none))))))) else (if p < 1082133563377 then (if p < 1049919799847 then (if p < 947946246131 then (if p < 904079325647 then (if p < 903987482819 then (if p == 898575058937 then some 814559 else none) else (if p == 903987482819 then some 208631 else none)) else (if p < 912400563667 then (if p == 904079325647 then some 174673 else none) else (if p < 925854124889 then (if p == 912400563667 then some 106853 else none) else (if p == 925854124889 then some 255247 else none)))) else (if p < 998200505009 then (if p < 956647842013 then (if p == 947946246131 then some 437071 else none) else (if p < 995231785721 then (if p == 956647842013 then some 245087 else none) else (if p == 995231785721 then some 694069 else none))) else (if p < 1007850484513 then (if p == 998200505009 then some 455827 else none) else (if p < 1049792062457 then (if p == 1007850484513 then some 926489 else none) else (if p == 1049792062457 then some 492673 else none))))) else (if p < 1073228854813 then (if p < 1062957740641 then (if p < 1058165485037 then (if p == 1049919799847 then some 90059 else none) else (if p == 1058165485037 then some 92921 else none)) else (if p < 1064880407287 then (if p == 1062957740641 then some 673811 else none) else (if p < 1071376537741 then (if p == 1064880407287 then some 895861 else none) else (if p == 1071376537741 then some 329267 else none)))) else (if p < 1079649353659 then (if p < 1073472995323 then (if p == 1073228854813 then some 695771 else none) else (if p < 1073473388527 then (if p == 1073472995323 then some 502451 else none) else (if p == 1073473388527 then some 830311 else none))) else (if p < 1079756893909 then (if p == 1079649353659 then some 1019471 else none) else (if p < 1082123026417 then (if p == 1079756893909 then some 768221 else none) else (if p == 1082123026417 then some 434813 else none)))))) else (if p < 1295579224391 then (if p < 1198091649011 then (if p < 1119776350337 then (if p < 1099442888701 then (if p == 1082133563377 then some 95507 else none) else (if p == 1099442888701 then some 856733 else none)) else (if p < 1123397821409 then (if p == 1119776350337 then some 935213 else none) else (if p < 1191055772581 then (if p == 1123397821409 then some 841849 else none) else (if p == 1191055772581 then some 236429 else none)))) else (if p < 1237057026131 then (if p < 1207460955641 then (if p == 1198091649011 then some 331141 else none) else (if p < 1207650428903 then (if p == 1207460955641 then some 332183 else none) else (if p == 1207650428903 then some 412663 else none))) else (if p < 1254036996083 then (if p == 1237057026131 then some 485509 else none) else (if p < 1263883251703 then (if p == 1254036996083 then some 283837 else none) else (if p == 1263883251703 then some 271807 else none))))) else (if p < 1397784299953 then (if p < 1316515970971 then (if p < 1300885198477 then (if p == 1295579224391 then some 859861 else none) else (if p == 1300885198477 then some 132947 else none)) else (if p < 1384830738019 then (if p == 1316515970971 then some 332461 else none) else (if p < 1397725622257 then (if p == 1384830738019 then some 792703 else none) else (if p == 1397725622257 then some 169003 else none)))) else (if p < 1464490120147 then (if p < 1419113053859 then (if p == 1397784299953 then some 472751 else none) else (if p < 1437937514887 then (if p == 1419113053859 then some 478099 else none) else (if p == 1437937514887 then some 843613 else none))) else (if p < 1465744982263 then (if p == 1464490120147 then some 680633 else none) else (if p < 1474254353137 then (if p == 1465744982263 then some 87103 else none) else (if p == 1474254353137 then some 802729 else none))))))))) else (if p < 3644364068941 then (if p < 2377854332921 then (if p < 1892014286059 then (if p < 1769307144601 then (if p < 1597435183051 then (if p < 1525485216113 then (if p < 1486161609809 then (if p == 1474583068657 then some 28723 else none) else (if p == 1486161609809 then some 261713 else none)) else (if p < 1525529135561 then (if p == 1525485216113 then some 243517 else none) else (if p < 1579739376619 then (if p == 1525529135561 then some 662143 else none) else (if p == 1579739376619 then some 172517 else none)))) else (if p < 1600945629259 then (if p < 1597518381853 then (if p == 1597435183051 then some 432613 else none) else (if p == 1597518381853 then some 491261 else none)) else (if p < 1671812843509 then (if p == 1600945629259 then some 326993 else none) else (if p < 1749819045089 then (if p == 1671812843509 then some 135727 else none) else (if p == 1749819045089 then some 602377 else none))))) else (if p < 1824598861051 then (if p < 1783049349121 then (if p < 1769316016123 then (if p == 1769307144601 then some 230807 else none) else (if p == 1769316016123 then some 546053 else none)) else (if p < 1783174789691 then (if p == 1783049349121 then some 329533 else none) else (if p < 1797150117137 then (if p == 1783174789691 then some 102299 else none) else (if p == 1797150117137 then some 393637 else none)))) else (if p < 1855123863161 then (if p < 1836572513311 then (if p == 1824598861051 then some 1064243 else none) else (if p < 1855082594933 then (if p == 1836572513311 then some 1131829 else none) else (if p == 1855082594933 then some 364417 else none))) else (if p < 1863896516551 then (if p == 1855123863161 then some 962041 else none) else (if p < 1866398158831 then (if p == 1863896516551 then some 1337969 else none) else (if p == 1866398158831 then some 494267 else none)))))) else (if p < 2045462081269 then (if p < 1928154220457 then (if p < 1892722187137 then (if p < 1892015554069 then (if p == 1892014286059 then some 613651 else none) else (if p == 1892015554069 then some 178987 else none)) else (if p < 1916724665881 then (if p == 1892722187137 then some 380837 else none) else (if p < 1924013227541 then (if p == 1916724665881 then some 245723 else none) else (if p == 1924013227541 then some 207331 else none)))) else (if p < 2006258724857 then (if p < 1990714599421 then (if p == 1928154220457 then some 346867 else none) else (if p < 1997151651829 then (if p == 1990714599421 then some 644617 else none) else (if p == 1997151651829 then some 1327019 else none))) else (if p < 2006265984377 then (if p == 2006258724857 then some 432121 else none) else (if p < 2012532858859 then (if p == 2006265984377 then some 959659 else none) else (if p == 2012532858859 then some 1060349 else none))))) else (if p < 2113652457463 then (if p < 2065731084649 then (if p < 2065170302953 then (if p == 2045462081269 then some 910661 else none) else (if p == 2065170302953 then some 325189 else none)) else (if p < 2089216017277 then (if p == 2065731084649 then some 811819 else none) else (if p < 2089866158059 then (if p == 2089216017277 then some 334549 else none) else (if p == 2089866158059 then some 346849 else none)))) else (if p < 2202765623281 then (if p < 2130303778807 then (if p == 2113652457463 then some 312353 else none) else (if p < 2146720267231 then (if p == 2130303778807 then some 330887 else none) else (if p == 2146720267231 then some 782497 else none))) else (if p < 2206672125703 then (if p == 2202765623281 then some 599309 else none) else (if p < 2340553605361 then (if p == 2206672125703 then some 158591 else none) else (if p == 2340553605361 then some 132947 else none))))))) else (if p < 2885630820337 then (if p < 2492909899607 then (if p < 2428968838111 then (if p < 2396289762263 then (if p < 2396271369241 then (if p == 2377854332921 then some 336901 else none) else (if p == 2396271369241 then some 103231 else none)) else (if p < 2410596311009 then (if p == 2396289762263 then some 213359 else none) else (if p < 2415300758777 then (if p == 2410596311009 then some 630899 else none) else (if p == 2415300758777 then some 885161 else none)))) else (if p < 2473750165043 then (if p < 2454260127727 then (if p == 2428968838111 then some 356101 else none) else (if p < 2467439849561 then (if p == 2454260127727 then some 1094143 else none) else (if p == 2467439849561 then some 424519 else none))) else (if p < 2488144773089 then (if p == 2473750165043 then some 686773 else none) else (if p < 2488398766141 then (if p == 2488144773089 then some 559799 else none) else (if p == 2488398766141 then some 191497 else none))))) else (if p < 2551239544691 then (if p < 2507718539489 then (if p < 2493187620851 then (if p == 2492909899607 then some 327983 else none) else (if p == 2493187620851 then some 535273 else none)) else (if p < 2507952324313 then (if p == 2507718539489 then some 583181 else none) else (if p < 2508104108527 then (if p == 2507952324313 then some 149531 else none) else (if p == 2508104108527 then some 1545007 else none)))) else (if p < 2795844796373 then (if p < 2782679630813 then (if p == 2551239544691 then some 508951 else none) else (if p < 2795534436337 then (if p == 2782679630813 then some 891161 else none) else (if p == 2795534436337 then some 698939 else none))) else (if p < 2799702626297 then (if p == 2795844796373 then some 995461 else none) else (if p < 2843737316333 then (if p == 2799702626297 then some 454891 else none) else (if p == 2843737316333 then some 229423 else none)))))) else (if p < 3291214960939 then (if p < 3091873105669 then (if p < 2962750034183 then (if p < 2951739670483 then (if p == 2885630820337 then some 927727 else none) else (if p == 2951739670483 then some 419317 else none)) else (if p < 3036790842859 then (if p == 2962750034183 then some 530851 else none) else (if p < 3060520302659 then (if p == 3036790842859 then some 1425253 else none) else (if p == 3060520302659 then some 515323 else none)))) else (if p < 3220079640527 then (if p < 3092367114229 then (if p == 3091873105669 then some 1643497 else none) else (if p < 3170478295783 then (if p == 3092367114229 then some 715643 else none) else (if p == 3170478295783 then some 368773 else none))) else (if p < 3265115717623 then (if p == 3220079640527 then some 1592263 else none) else (if p < 3281345624581 then (if p == 3265115717623 then some 660217 else none) else (if p == 3281345624581 then some 62141 else none))))) else (if p < 3499601589739 then (if p < 3317254618529 then (if p < 3297852032413 then (if p == 3291214960939 then some 322537 else none) else (if p == 3297852032413 then some 1767763 else none)) else (if p < 3374869216711 then (if p == 3317254618529 then some 340937 else none) else (if p < 3401414803447 then (if p == 3374869216711 then some 1303807 else none) else (if p == 3401414803447 then some 1047341 else none)))) else (if p < 3594831003557 then (if p < 3508988280793 then (if p == 3499601589739 then some 126131 else none) else (if p < 3565971721183 then (if p == 3508988280793 then some 967721 else none) else (if p == 3565971721183 then some 253063 else none))) else (if p < 3637491010603 then (if p == 3594831003557 then some 911201 else none) else (if p < 3640750940327 then (if p == 3637491010603 then some 408389 else none) else (if p == 3640750940327 then some 1247549 else none)))))))) else (if p < 5102479049851 then (if p < 4122665287669 then (if p < 3856125211283 then (if p < 3710377524857 then (if p < 3664146595819 then (if p < 3644788365263 then (if p == 3644364068941 then some 1097869 else none) else (if p == 3644788365263 then some 318883 else none)) else (if p < 3681859878887 then (if p == 3664146595819 then some 1707941 else none) else (if p < 3710219457011 then (if p == 3681859878887 then some 619841 else none) else (if p == 3710219457011 then some 912061 else none)))) else (if p < 3732477415087 then (if p < 3710398756013 then (if p == 3710377524857 then some 532537 else none) else (if p == 3710398756013 then some 359581 else none)) else (if p < 3757134665353 then (if p == 3732477415087 then some 842939 else none) else (if p < 3791168198647 then (if p == 3757134665353 then some 1604651 else none) else (if p == 3791168198647 then some 285767 else none))))) else (if p < 3980948003321 then (if p < 3950307876847 then (if p < 3948520486117 then (if p == 3856125211283 then some 733147 else none) else (if p == 3948520486117 then some 861659 else none)) else (if p < 3950383335421 then (if p == 3950307876847 then some 1358831 else none) else (if p < 3970219396057 then (if p == 3950383335421 then some 221807 else none) else (if p == 3970219396057 then some 612113 else none)))) else (if p < 4012235290331 then (if p < 3993746235229 then (if p == 3980948003321 then some 192833 else none) else (if p < 4012026866843 then (if p == 3993746235229 then some 603949 else none) else (if p == 4012026866843 then some 145433 else none))) else (if p < 4025525205089 then (if p == 4012235290331 then some 1647307 else none) else (if p < 4036331452403 then (if p == 4025525205089 then some 1208657 else none) else (if p == 4036331452403 then some 971917 else none)))))) else (if p < 4592879668417 then (if p < 4260329948201 then (if p < 4193242845581 then (if p < 4161132494833 then (if p == 4122665287669 then some 482743 else none) else (if p == 4161132494833 then some 103231 else none)) else (if p < 4259794130887 then (if p == 4193242845581 then some 275153 else none) else (if p < 4260216235447 then (if p == 4259794130887 then some 161563 else none) else (if p == 4260216235447 then some 196039 else none)))) else (if p < 4397771554807 then (if p < 4354920759601 then (if p == 4260329948201 then some 1955831 else none) else (if p < 4397492864521 then (if p == 4354920759601 then some 1548929 else none) else (if p == 4397492864521 then some 168943 else none))) else (if p < 4422764996593 then (if p == 4397771554807 then some 602257 else none) else (if p < 4570637642743 then (if p == 4422764996593 then some 141403 else none) else (if p == 4570637642743 then some 1254079 else none))))) else (if p < 4931089480697 then (if p < 4792579524527 then (if p < 4792495482283 then (if p == 4592879668417 then some 634241 else none) else (if p == 4792495482283 then some 587101 else none)) else (if p < 4810131730097 then (if p == 4792579524527 then some 652849 else none) else (if p < 4909137963251 then (if p == 4810131730097 then some 635389 else none) else (if p == 4909137963251 then some 796001 else none)))) else (if p < 4947191136247 then (if p < 4937007985859 then (if p == 4931089480697 then some 191657 else none) else (if p < 4947171603431 then (if p == 4937007985859 then some 129589 else none) else (if p == 4947171603431 then some 585737 else none))) else (if p < 4986447437171 then (if p == 4947191136247 then some 2034283 else none) else (if p < 5045891560939 then (if p == 4986447437171 then some 1940597 else none) else (if p == 5045891560939 then some 1908979 else none))))))) else (if p < 5924737336163 then (if p < 5547456495601 then (if p < 5290662321029 then (if p < 5132594967433 then (if p < 5130095147911 then (if p == 5102479049851 then some 2062747 else none) else (if p == 5130095147911 then some 1142039 else none)) else (if p < 5142605457403 then (if p == 5132594967433 then some 1663951 else none) else (if p < 5261670813673 then (if p == 5142605457403 then some 566393 else none) else (if p == 5261670813673 then some 1727573 else none)))) else (if p < 5349430855687 then (if p < 5307948048371 then (if p == 5290662321029 then some 1503613 else none) else (if p < 5308252383911 then (if p == 5307948048371 then some 1039043 else none) else (if p == 5308252383911 then some 996019 else none))) else (if p < 5392309736213 then (if p == 5349430855687 then some 573887 else none) else (if p < 5522789892077 then (if p == 5392309736213 then some 838363 else none) else (if p == 5522789892077 then some 353653 else none))))) else (if p < 5687450468201 then (if p < 5669062045681 then (if p < 5664211245053 then (if p == 5547456495601 then some 1958959 else none) else (if p == 5664211245053 then some 1133897 else none)) else (if p < 5676047397829 then (if p == 5669062045681 then some 1806143 else none) else (if p < 5684404191481 then (if p == 5676047397829 then some 1359377 else none) else (if p == 5684404191481 then some 1163093 else none)))) else (if p < 5772072693547 then (if p < 5724587425783 then (if p == 5687450468201 then some 778769 else none) else (if p < 5772072693533 then (if p == 5724587425783 then some 2390431 else none) else (if p == 5772072693533 then some 1659239 else none))) else (if p < 5863659360253 then (if p == 5772072693547 then some 1640741 else none) else (if p < 5924080336373 then (if p == 5863659360253 then some 190207 else none) else (if p == 5924080336373 then some 426301 else none)))))) else (if p < 6269598474179 then (if p < 6058616922073 then (if p < 6025302245317 then (if p < 5925026413997 then (if p == 5924737336163 then some 653831 else none) else (if p == 5925026413997 then some 336827 else none)) else (if p < 6039329145847 then (if p == 6025302245317 then some 999611 else none) else (if p < 6046933297987 then (if p == 6039329145847 then some 2204327 else none) else (if p == 6046933297987 then some 1471031 else none)))) else (if p < 6168642846689 then (if p < 6101744150603 then (if p == 6058616922073 then some 323441 else none) else (if p < 6136433213419 then (if p == 6101744150603 then some 462953 else none) else (if p == 6136433213419 then some 549877 else none))) else (if p < 6184227471329 then (if p == 6168642846689 then some 2290571 else none) else (if p < 6241610884081 then (if p == 6184227471329 then some 514529 else none) else (if p == 6241610884081 then some 2370659 else none))))) else (if p < 6390496862951 then (if p < 6348808912877 then (if p < 6321757562257 then (if p == 6269598474179 then some 2182387 else none) else (if p == 6321757562257 then some 500723 else none)) else (if p < 6372661665847 then (if p == 6348808912877 then some 329551 else none) else (if p < 6389993976367 then (if p == 6372661665847 then some 681409 else none) else (if p == 6389993976367 then some 82981 else none)))) else (if p < 6584176449073 then (if p < 6532046782421 then (if p == 6390496862951 then some 614963 else none) else (if p < 6549191262193 then (if p == 6532046782421 then some 237361 else none) else (if p == 6549191262193 then some 431029 else none))) else (if p < 6610344386539 then (if p == 6584176449073 then some 589529 else none) else (if p < 6622839177203 then (if p == 6610344386539 then some 738053 else none) else (if p == 6622839177203 then some 667361 else none)))))))))) else (if p < 24771699039793 then (if p < 13191648223541 then (if p < 9404385960929 then (if p < 8071866950647 then (if p < 7420344140213 then (if p < 7118715801553 then (if p < 6648608587721 then (if p < 6647791435751 then (if p == 6647526979571 then some 214673 else none) else (if p == 6647791435751 then some 725861 else none)) else (if p < 7027496816609 then (if p == 6648608587721 then some 479243 else none) else (if p < 7053719839619 then (if p == 7027496816609 then some 1524253 else none) else (if p == 7053719839619 then some 506929 else none)))) else (if p < 7188743223413 then (if p < 7132861168891 then (if p == 7118715801553 then some 2364611 else none) else (if p == 7132861168891 then some 674083 else none)) else (if p < 7362782742521 then (if p == 7188743223413 then some 368773 else none) else (if p < 7383034699757 then (if p == 7362782742521 then some 1366877 else none) else (if p == 7383034699757 then some 1937087 else none))))) else (if p < 7582331537687 then (if p < 7523021852701 then (if p < 7464243368129 then (if p == 7420344140213 then some 1739669 else none) else (if p == 7464243368129 then some 564643 else none)) else (if p < 7523823480247 then (if p == 7523021852701 then some 774017 else none) else (if p < 7578664991917 then (if p == 7523823480247 then some 223903 else none) else (if p == 7578664991917 then some 90697 else none)))) else (if p < 7961889742823 then (if p < 7647095569153 then (if p == 7582331537687 then some 1655827 else none) else (if p < 7833021705433 then (if p == 7647095569153 then some 2330591 else none) else (if p == 7833021705433 then some 1210883 else none))) else (if p < 7988591656819 then (if p == 7961889742823 then some 792461 else none) else (if p < 8010282827773 then (if p == 7988591656819 then some 751787 else none) else (if p == 8010282827773 then some 2188447 else none)))))) else (if p < 8786396785363 then (if p < 8585798082181 then (if p < 8463409020251 then (if p < 8150355226597 then (if p == 8071866950647 then some 793901 else none) else (if p == 8150355226597 then some 1116337 else none)) else (if p < 8503628206093 then (if p == 8463409020251 then some 381989 else none) else (if p < 8520107823361 then (if p == 8503628206093 then some 2829703 else none) else (if p == 8520107823361 then some 2279261 else none)))) else (if p < 8590997408881 then (if p < 8587719540247 then (if p == 8585798082181 then some 994339 else none) else (if p < 8587783438327 then (if p == 8587719540247 then some 137519 else none) else (if p == 8587783438327 then some 51539 else none))) else (if p < 8677802115053 then (if p == 8590997408881 then some 299699 else none) else (if p < 8777902521457 then (if p == 8677802115053 then some 152597 else none) else (if p == 8777902521457 then some 869293 else none))))) else (if p < 9011504895563 then (if p < 8854713672001 then (if p < 8795543172071 then (if p == 8786396785363 then some 467629 else none) else (if p == 8795543172071 then some 951437 else none)) else (if p < 8887296718133 then (if p == 8854713672001 then some 2523223 else none) else (if p < 9011203666301 then (if p == 8887296718133 then some 2345887 else none) else (if p == 9011203666301 then some 462361 else none)))) else (if p < 9217011184961 then (if p < 9082587119597 then (if p == 9011504895563 then some 309493 else none) else (if p < 9129767107193 then (if p == 9082587119597 then some 1326287 else none) else (if p == 9129767107193 then some 214519 else none))) else (if p < 9288871366627 then (if p == 9217011184961 then some 1621093 else none) else (if p < 9288878674417 then (if p == 9288871366627 then some 741343 else none) else (if p == 9288878674417 then some 462263 else none))))))) else (if p < 11454587313721 then (if p < 10651475599339 then (if p < 9972837969383 then (if p < 9640313028209 then (if p < 9585743366411 then (if p == 9404385960929 then some 176921 else none) else (if p == 9585743366411 then some 2035867 else none)) else (if p < 9655807900243 then (if p == 9640313028209 then some 1043089 else none) else (if p < 9893792710631 then (if p == 9655807900243 then some 286541 else none) else (if p == 9893792710631 then some 504563 else none)))) else (if p < 10365725756921 then (if p < 10269253116349 then (if p == 9972837969383 then some 334447 else none) else (if p < 10365722978297 then (if p == 10269253116349 then some 2881951 else none) else (if p == 10365722978297 then some 2093827 else none))) else (if p < 10534212597331 then (if p == 10365725756921 then some 85577 else none) else (if p < 10598905544671 then (if p == 10534212597331 then some 1105457 else none) else (if p == 10598905544671 then some 480391 else none))))) else (if p < 11090793365657 then (if p < 10700364651533 then (if p < 10698738285463 then (if p == 10651475599339 then some 445699 else none) else (if p == 10698738285463 then some 1109257 else none)) else (if p < 10734403747819 then (if p == 10700364651533 then some 3267697 else none) else (if p < 11072119504877 then (if p == 10734403747819 then some 717463 else none) else (if p == 11072119504877 then some 2713391 else none)))) else (if p < 11285735220371 then (if p < 11132521608653 then (if p == 11090793365657 then some 2069681 else none) else (if p < 11285263207457 then (if p == 11132521608653 then some 1066561 else none) else (if p == 11285263207457 then some 1989151 else none))) else (if p < 11328422490107 then (if p == 11285735220371 then some 562663 else none) else (if p < 11367409456057 then (if p == 11328422490107 then some 343583 else none) else (if p == 11367409456057 then some 2035303 else none)))))) else (if p < 12302355005419 then (if p < 11886843573739 then (if p < 11715908558947 then (if p < 11590899399403 then (if p == 11454587313721 then some 1299869 else none) else (if p == 11590899399403 then some 2904857 else none)) else (if p < 11808137519683 then (if p == 11715908558947 then some 473633 else none) else (if p < 11851000578041 then (if p == 11808137519683 then some 3161519 else none) else (if p == 11851000578041 then some 3243589 else none)))) else (if p < 12110196845561 then (if p < 11943382893671 then (if p == 11886843573739 then some 1408661 else none) else (if p < 12048375156757 then (if p == 11943382893671 then some 821101 else none) else (if p == 12048375156757 then some 1599271 else none))) else (if p < 12203446993097 then (if p == 12110196845561 then some 232823 else none) else (if p < 12272869031659 then (if p == 12203446993097 then some 917041 else none) else (if p == 12272869031659 then some 250741 else none))))) else (if p < 12539196917419 then (if p < 12367995863009 then (if p < 12367929008579 then (if p == 12302355005419 then some 521317 else none) else (if p == 12367929008579 then some 2752601 else none)) else (if p < 12506392754893 then (if p == 12367995863009 then some 307187 else none) else (if p < 12539181281239 then (if p == 12506392754893 then some 1222373 else none) else (if p == 12539181281239 then some 2731013 else none)))) else (if p < 12937205302501 then (if p < 12539677912459 then (if p == 12539196917419 then some 177101 else none) else (if p < 12781722099961 then (if p == 12539677912459 then some 747343 else none) else (if p == 12781722099961 then some 546323 else none))) else (if p < 13088394886141 then (if p == 12937205302501 then some 2787121 else none) else (if p < 13091060315131 then (if p == 13088394886141 then some 342791 else none) else (if p == 13091060315131 then some 2686777 else none)))))))) else (if p < 19322371189997 then (if p < 15977153495189 then (if p < 14772771232459 then (if p < 13516087873517 then (if p < 13295595552521 then (if p < 13191652363397 then (if p == 13191648223541 then some 1420259 else none) else (if p == 13191652363397 then some 212447 else none)) else (if p < 13297193177083 then (if p == 13295595552521 then some 974591 else none) else (if p < 13480433789623 then (if p == 13297193177083 then some 1390757 else none) else (if p == 13480433789623 then some 2368039 else none)))) else (if p < 13902631624771 then (if p < 13826077455217 then (if p == 13516087873517 then some 511361 else none) else (if p == 13826077455217 then some 3334147 else none)) else (if p < 14265722339311 then (if p == 13902631624771 then some 273901 else none) else (if p < 14267125979123 then (if p == 14265722339311 then some 889519 else none) else (if p == 14267125979123 then some 2683169 else none))))) else (if p < 15434146643941 then (if p < 14912065659847 then (if p < 14840689065947 then (if p == 14772771232459 then some 503389 else none) else (if p == 14840689065947 then some 591581 else none)) else (if p < 15019174825939 then (if p == 14912065659847 then some 3645767 else none) else (if p < 15032411923561 then (if p == 15019174825939 then some 229459 else none) else (if p == 15032411923561 then some 741227 else none)))) else (if p < 15762815171303 then (if p < 15510578987413 then (if p == 15434146643941 then some 475333 else none) else (if p < 15577799331301 then (if p == 15510578987413 then some 318403 else none) else (if p == 15577799331301 then some 513781 else none))) else (if p < 15800412930023 then (if p == 15762815171303 then some 71413 else none) else (if p < 15923615476721 then (if p == 15800412930023 then some 283159 else none) else (if p == 15923615476721 then some 341701 else none)))))) else (if p < 16644980330453 then (if p < 16300490900251 then (if p < 15988329984733 then (if p < 15977213206979 then (if p == 15977153495189 then some 1251671 else none) else (if p == 15977213206979 then some 282409 else none)) else (if p < 16143864974647 then (if p == 15988329984733 then some 605167 else none) else (if p < 16184355888823 then (if p == 16143864974647 then some 3875623 else none) else (if p == 16184355888823 then some 1001389 else none)))) else (if p < 16363793210839 then (if p < 16300935665611 then (if p == 16300490900251 then some 763999 else none) else (if p < 16363741511659 then (if p == 16300935665611 then some 745609 else none) else (if p == 16363741511659 then some 3451961 else none))) else (if p < 16566350708681 then (if p == 16363793210839 then some 1443803 else none) else (if p < 16568246806577 then (if p == 16566350708681 then some 375367 else none) else (if p == 16568246806577 then some 488723 else none))))) else (if p < 18461432608657 then (if p < 17172428569927 then (if p < 16786755785797 then (if p == 16644980330453 then some 1251011 else none) else (if p == 16786755785797 then some 2111731 else none)) else (if p < 17317255835683 then (if p == 17172428569927 then some 521021 else none) else (if p < 18283639815913 then (if p == 17317255835683 then some 3132121 else none) else (if p == 18283639815913 then some 3600689 else none)))) else (if p < 19019551260263 then (if p < 18723764688341 then (if p == 18461432608657 then some 461861 else none) else (if p < 18872361842701 then (if p == 18723764688341 then some 674239 else none) else (if p == 18872361842701 then some 3648581 else none))) else (if p < 19172656076207 then (if p == 19019551260263 then some 2338703 else none) else (if p < 19243453865893 then (if p == 19172656076207 then some 1885259 else none) else (if p == 19243453865893 then some 1311407 else none))))))) else (if p < 21893732050387 then (if p < 20301764493337 then (if p < 19711699193831 then (if p < 19636435394951 then (if p < 19463603731813 then (if p == 19322371189997 then some 2625533 else none) else (if p == 19463603731813 then some 614983 else none)) else (if p < 19688073747491 then (if p == 19636435394951 then some 1942183 else none) else (if p < 19703498063429 then (if p == 19688073747491 then some 399887 else none) else (if p == 19703498063429 then some 718897 else none)))) else (if p < 19904684177341 then (if p < 19749124465409 then (if p == 19711699193831 then some 362213 else none) else (if p < 19881562989553 then (if p == 19749124465409 then some 938537 else none) else (if p == 19881562989553 then some 1234133 else none))) else (if p < 19904724354929 then (if p == 19904684177341 then some 285377 else none) else (if p < 20180469212129 then (if p == 19904724354929 then some 1320623 else none) else (if p == 20180469212129 then some 2024977 else none))))) else (if p < 20729877772067 then (if p < 20339803164139 then (if p < 20338861908139 then (if p == 20301764493337 then some 1525877 else none) else (if p == 20338861908139 then some 238093 else none)) else (if p < 20406973235149 then (if p == 20339803164139 then some 733099 else none) else (if p < 20569185583097 then (if p == 20406973235149 then some 2596057 else none) else (if p == 20569185583097 then some 3472831 else none)))) else (if p < 21163299901409 then (if p < 20888091099097 then (if p == 20729877772067 then some 2910233 else none) else (if p < 21065739511303 then (if p == 20888091099097 then some 1864039 else none) else (if p == 21065739511303 then some 2452393 else none))) else (if p < 21398581837811 then (if p == 21163299901409 then some 788701 else none) else (if p < 21467202846689 then (if p == 21398581837811 then some 2385349 else none) else (if p == 21467202846689 then some 363359 else none)))))) else (if p < 22961155902221 then (if p < 22569054843641 then (if p < 22161349672939 then (if p < 21986174687419 then (if p == 21893732050387 then some 1303739 else none) else (if p == 21986174687419 then some 367231 else none)) else (if p < 22363919187161 then (if p == 22161349672939 then some 614483 else none) else (if p < 22368097411057 then (if p == 22363919187161 then some 94903 else none) else (if p == 22368097411057 then some 4204709 else none)))) else (if p < 22675047759601 then (if p < 22573542752251 then (if p == 22569054843641 then some 3453943 else none) else (if p < 22574169819623 then (if p == 22573542752251 then some 3489817 else none) else (if p == 22574169819623 then some 1547879 else none))) else (if p < 22721763917821 then (if p == 22675047759601 then some 3640859 else none) else (if p < 22906558986877 then (if p == 22721763917821 then some 266353 else none) else (if p == 22906558986877 then some 1223437 else none))))) else (if p < 23452858205177 then (if p < 23141724558317 then (if p < 23087511903217 then (if p == 22961155902221 then some 3648947 else none) else (if p == 23087511903217 then some 283837 else none)) else (if p < 23231909336413 then (if p == 23141724558317 then some 465277 else none) else (if p < 23428867719883 then (if p == 23231909336413 then some 2247559 else none) else (if p == 23428867719883 then some 381343 else none)))) else (if p < 24157316583391 then (if p < 23590423759339 then (if p == 23452858205177 then some 553759 else none) else (if p < 23636614316023 then (if p == 23590423759339 then some 319691 else none) else (if p == 23636614316023 then some 3052421 else none))) else (if p < 24182262835681 then (if p == 24157316583391 then some 856417 else none) else (if p < 24737501652089 then (if p == 24182262835681 then some 440903 else none) else (if p == 24737501652089 then some 3262429 else none))))))))) else (if p < 45142926557177 then (if p < 33680897132507 then (if p < 28758930972647 then (if p < 26335093137653 then (if p < 25363828709357 then (if p < 25078362683509 then (if p < 24932237185859 then (if p == 24771699039793 then some 237701 else none) else (if p == 24932237185859 then some 4449637 else none)) else (if p < 25336517276971 then (if p == 25078362683509 then some 971981 else none) else (if p < 25363529859047 then (if p == 25336517276971 then some 333691 else none) else (if p == 25363529859047 then some 4744409 else none)))) else (if p < 25560294109663 then (if p < 25511570964419 then (if p == 25363828709357 then some 354307 else none) else (if p == 25511570964419 then some 417541 else none)) else (if p < 25711263823339 then (if p == 25560294109663 then some 1894931 else none) else (if p < 25763361226727 then (if p == 25711263823339 then some 234287 else none) else (if p == 25763361226727 then some 1268053 else none))))) else (if p < 27157474399597 then (if p < 26441495349739 then (if p < 26339028497137 then (if p == 26335093137653 then some 1299457 else none) else (if p == 26339028497137 then some 404843 else none)) else (if p < 26541277814629 then (if p == 26441495349739 then some 118127 else none) else (if p < 26750230233329 then (if p == 26541277814629 then some 4453177 else none) else (if p == 26750230233329 then some 2732813 else none)))) else (if p < 28062187524073 then (if p < 27652683347953 then (if p == 27157474399597 then some 2146663 else none) else (if p < 28061671592041 then (if p == 27652683347953 then some 781069 else none) else (if p == 28061671592041 then some 558149 else none))) else (if p < 28066765290457 then (if p == 28062187524073 then some 1959773 else none) else (if p < 28531444675567 then (if p == 28066765290457 then some 377459 else none) else (if p == 28531444675567 then some 383297 else none)))))) else (if p < 30333072308711 then (if p < 29911711372397 then (if p < 29156356064243 then (if p < 28759044439277 then (if p == 28758930972647 then some 1092667 else none) else (if p == 28759044439277 then some 538789 else none)) else (if p < 29683161759707 then (if p == 29156356064243 then some 2063141 else none) else (if p < 29860785291247 then (if p == 29683161759707 then some 837817 else none) else (if p == 29860785291247 then some 1856237 else none)))) else (if p < 30093619298297 then (if p < 30038840770529 then (if p == 29911711372397 then some 102337 else none) else (if p < 30092192715251 then (if p == 30038840770529 then some 2331557 else none) else (if p == 30092192715251 then some 541817 else none))) else (if p < 30095663824847 then (if p == 30093619298297 then some 3585293 else none) else (if p < 30331033729511 then (if p == 30095663824847 then some 107357 else none) else (if p == 30331033729511 then some 2433001 else none))))) else (if p < 31155201871741 then (if p < 30508292862209 then (if p < 30334077105131 then (if p == 30333072308711 then some 2291197 else none) else (if p == 30334077105131 then some 2466367 else none)) else (if p < 30978693253957 then (if p == 30508292862209 then some 865721 else none) else (if p < 31025830364941 then (if p == 30978693253957 then some 216947 else none) else (if p == 31025830364941 then some 252209 else none)))) else (if p < 32097875260013 then (if p < 31948703661079 then (if p == 31155201871741 then some 349567 else none) else (if p < 31954424872939 then (if p == 31948703661079 then some 838769 else none) else (if p == 31954424872939 then some 949987 else none))) else (if p < 32287953780727 then (if p == 32097875260013 then some 2241599 else none) else (if p < 33595145788403 then (if p == 32287953780727 then some 2853737 else none) else (if p == 33595145788403 then some 5351329 else none))))))) else (if p < 39570647672057 then (if p < 36438960491489 then (if p < 35109554676619 then (if p < 34084466197471 then (if p < 34015748741617 then (if p == 33680897132507 then some 195709 else none) else (if p == 34015748741617 then some 358747 else none)) else (if p < 34192444954813 then (if p == 34084466197471 then some 1392271 else none) else (if p < 34552363683829 then (if p == 34192444954813 then some 446477 else none) else (if p == 34552363683829 then some 228451 else none)))) else (if p < 35182219886543 then (if p < 35145587133403 then (if p == 35109554676619 then some 367453 else none) else (if p < 35181956169847 then (if p == 35145587133403 then some 3708307 else none) else (if p == 35181956169847 then some 976187 else none))) else (if p < 35313221103613 then (if p == 35182219886543 then some 2175559 else none) else (if p < 35454917280247 then (if p == 35313221103613 then some 562493 else none) else (if p == 35454917280247 then some 963173 else none))))) else (if p < 38326293430253 then (if p < 36865032410443 then (if p < 36611645856713 then (if p == 36438960491489 then some 3908767 else none) else (if p == 36611645856713 then some 2787289 else none)) else (if p < 37627183567339 then (if p == 36865032410443 then some 1767569 else none) else (if p < 37744720740343 then (if p == 37627183567339 then some 1550827 else none) else (if p == 37744720740343 then some 3228293 else none)))) else (if p < 38644889812973 then (if p < 38345352210617 then (if p == 38326293430253 then some 3219311 else none) else (if p < 38644884908891 then (if p == 38345352210617 then some 819367 else none) else (if p == 38644884908891 then some 1841111 else none))) else (if p < 39194336753137 then (if p == 38644889812973 then some 346877 else none) else (if p < 39376182718451 then (if p == 39194336753137 then some 107687 else none) else (if p == 39376182718451 then some 202493 else none)))))) else (if p < 42557421089419 then (if p < 39886570930067 then (if p < 39582305346043 then (if p < 39577473529337 then (if p == 39570647672057 then some 196643 else none) else (if p == 39577473529337 then some 3451829 else none)) else (if p < 39729760169453 then (if p == 39582305346043 then some 1539793 else none) else (if p < 39814270893829 then (if p == 39729760169453 then some 1136623 else none) else (if p == 39814270893829 then some 3394907 else none)))) else (if p < 40816736234363 then (if p < 39891601293287 then (if p == 39886570930067 then some 5570197 else none) else (if p < 40127563727863 then (if p == 39891601293287 then some 1199189 else none) else (if p == 40127563727863 then some 2459161 else none))) else (if p < 41138209173497 then (if p == 40816736234363 then some 319993 else none) else (if p < 41533314759403 then (if p == 41138209173497 then some 4849043 else none) else (if p == 41533314759403 then some 3182341 else none))))) else (if p < 43814091751897 then (if p < 42931071424819 then (if p < 42600874639339 then (if p == 42557421089419 then some 204601 else none) else (if p == 42600874639339 then some 2437429 else none)) else (if p < 43214597783317 then (if p == 42931071424819 then some 5529911 else none) else (if p < 43811409816277 then (if p == 43214597783317 then some 1478293 else none) else (if p == 43811409816277 then some 350587 else none)))) else (if p < 44530135934957 then (if p < 43977696875509 then (if p == 43814091751897 then some 6017929 else none) else (if p < 43977774858179 then (if p == 43977696875509 then some 1123541 else none) else (if p == 43977774858179 then some 363947 else none))) else (if p < 44788904753783 then (if p == 44530135934957 then some 660547 else none) else (if p < 45085703378141 then (if p == 44788904753783 then some 481549 else none) else (if p == 45085703378141 then some 1396949 else none)))))))) else (if p < 62664452448217 then (if p < 53182382211047 then (if p < 49718156115697 then (if p < 46924411174903 then (if p < 45801349464061 then (if p < 45148394225651 then (if p == 45142926557177 then some 429731 else none) else (if p == 45148394225651 then some 2105273 else none)) else (if p < 46283992141787 then (if p == 45801349464061 then some 5832049 else none) else (if p < 46640852078921 then (if p == 46283992141787 then some 519151 else none) else (if p == 46640852078921 then some 289999 else none)))) else (if p < 48435603591211 then (if p < 47557086638059 then (if p == 46924411174903 then some 3995083 else none) else (if p < 47768103486611 then (if p == 47557086638059 then some 227597 else none) else (if p == 47768103486611 then some 152717 else none))) else (if p < 48971692523629 then (if p == 48435603591211 then some 1626461 else none) else (if p < 49537403074333 then (if p == 48971692523629 then some 1306477 else none) else (if p == 49537403074333 then some 4196303 else none))))) else (if p < 52501580087287 then (if p < 50153654525419 then (if p < 49932499927253 then (if p == 49718156115697 then some 1553737 else none) else (if p == 49932499927253 then some 115741 else none)) else (if p < 51127290691571 then (if p == 50153654525419 then some 2889457 else none) else (if p < 51526519750631 then (if p == 51127290691571 then some 447211 else none) else (if p == 51526519750631 then some 179381 else none)))) else (if p < 52772934254771 then (if p < 52670959397509 then (if p == 52501580087287 then some 182561 else none) else (if p < 52724706783187 then (if p == 52670959397509 then some 103007 else none) else (if p == 52724706783187 then some 2021077 else none))) else (if p < 53182094573561 then (if p == 52772934254771 then some 915251 else none) else (if p < 53182178696827 then (if p == 53182094573561 then some 1156747 else none) else (if p == 53182178696827 then some 313763 else none)))))) else (if p < 57857407598971 then (if p < 54554567287237 then (if p < 53572282130261 then (if p < 53247528198349 then (if p == 53182382211047 then some 754081 else none) else (if p == 53247528198349 then some 2980217 else none)) else (if p < 53611384517413 then (if p == 53572282130261 then some 1865321 else none) else (if p < 54287412905897 then (if p == 53611384517413 then some 4254049 else none) else (if p == 54287412905897 then some 318683 else none)))) else (if p < 56071979794417 then (if p < 55283552968691 then (if p == 54554567287237 then some 592793 else none) else (if p < 55810403410501 then (if p == 55283552968691 then some 1072823 else none) else (if p == 55810403410501 then some 221723 else none))) else (if p < 56182038558727 then (if p == 56071979794417 then some 1954159 else none) else (if p < 57061453459447 then (if p == 56182038558727 then some 6521759 else none) else (if p == 57061453459447 then some 6145553 else none))))) else (if p < 59632534477921 then (if p < 57967332914753 then (if p < 57935788950313 then (if p == 57857407598971 then some 135059 else none) else (if p == 57935788950313 then some 1063813 else none)) else (if p < 58309825103071 then (if p == 57967332914753 then some 5277589 else none) else (if p < 58909758037817 then (if p == 58309825103071 then some 2500889 else none) else (if p == 58909758037817 then some 407257 else none)))) else (if p < 60666137214973 then (if p < 60114159272341 then (if p == 59632534477921 then some 435923 else none) else (if p < 60114273042403 then (if p == 60114159272341 then some 816427 else none) else (if p == 60114273042403 then some 1074371 else none))) else (if p < 61226590675567 then (if p == 60666137214973 then some 641213 else none) else (if p < 61568423297233 then (if p == 61226590675567 then some 616433 else none) else (if p == 61568423297233 then some 3804893 else none))))))) else (if p < 76531645447781 then (if p < 67715796566003 then (if p < 63459949945331 then (if p < 62969981257171 then (if p < 62672038884877 then (if p == 62664452448217 then some 832487 else none) else (if p == 62672038884877 then some 179483 else none)) else (if p < 63153717400153 then (if p == 62969981257171 then some 280207 else none) else (if p < 63204646897163 then (if p == 63153717400153 then some 2556761 else none) else (if p == 63204646897163 then some 1959319 else none)))) else (if p < 63989115533041 then (if p < 63702833351411 then (if p == 63459949945331 then some 584879 else none) else (if p < 63702953754611 then (if p == 63702833351411 then some 156659 else none) else (if p == 63702953754611 then some 3150107 else none))) else (if p < 64485983285233 then (if p == 63989115533041 then some 132361 else none) else (if p < 65962392967829 then (if p == 64485983285233 then some 3458053 else none) else (if p == 65962392967829 then some 1553707 else none))))) else (if p < 71333822646739 then (if p < 70767560704459 then (if p < 68702161731023 then (if p == 67715796566003 then some 226871 else none) else (if p == 68702161731023 then some 6772837 else none)) else (if p < 70776740904689 then (if p == 70767560704459 then some 331651 else none) else (if p < 70917939902461 then (if p == 70776740904689 then some 6739409 else none) else (if p == 70917939902461 then some 1408961 else none)))) else (if p < 74310640058353 then (if p < 73721892658273 then (if p == 71333822646739 then some 6274783 else none) else (if p < 73739488106353 then (if p == 73721892658273 then some 3926891 else none) else (if p == 73739488106353 then some 2075599 else none))) else (if p < 74657289994219 then (if p == 74310640058353 then some 458849 else none) else (if p < 75230218527019 then (if p == 74657289994219 then some 505097 else none) else (if p == 75230218527019 then some 1906187 else none)))))) else (if p < 82925616266477 then (if p < 78467297615827 then (if p < 76680882329081 then (if p < 76680828870311 then (if p == 76531645447781 then some 2145307 else none) else (if p == 76680828870311 then some 2296837 else none)) else (if p < 76681574350811 then (if p == 76680882329081 then some 2228507 else none) else (if p < 78354708037807 then (if p == 76681574350811 then some 2664241 else none) else (if p == 78354708037807 then some 1579363 else none)))) else (if p < 79783211040713 then (if p < 78546361890791 then (if p == 78467297615827 then some 722479 else none) else (if p < 79154833812797 then (if p == 78546361890791 then some 1374547 else none) else (if p == 79154833812797 then some 225767 else none))) else (if p < 80888528195581 then (if p == 79783211040713 then some 4838159 else none) else (if p < 82271719971053 then (if p == 80888528195581 then some 6420737 else none) else (if p == 82271719971053 then some 1557089 else none))))) else (if p < 85877702163779 then (if p < 85196128840819 then (if p < 84104278161413 then (if p == 82925616266477 then some 7309079 else none) else (if p == 84104278161413 then some 532391 else none)) else (if p < 85594334026727 then (if p == 85196128840819 then some 249947 else none) else (if p < 85751001776101 then (if p == 85594334026727 then some 249217 else none) else (if p == 85751001776101 then some 2540663 else none)))) else (if p < 89456372088817 then (if p < 86947729543141 then (if p == 85877702163779 then some 1539799 else none) else (if p < 87465890119961 then (if p == 86947729543141 then some 5425711 else none) else (if p == 87465890119961 then some 420569 else none))) else (if p < 89461473455381 then (if p == 89456372088817 then some 3872153 else none) else (if p < 89472758708521 then (if p == 89461473455381 then some 2417203 else none) else (if p == 89472758708521 then some 412717 else none))))))))))) else (if p < 1444570876486631 then (if p < 303310000605739 then (if p < 154294715162941 then (if p < 119674738685933 then (if p < 105342125905859 then (if p < 100785437365211 then (if p < 96865296189677 then (if p < 92333718500581 then (if p < 90358464612313 then (if p == 89582240618537 then some 228887 else none) else (if p == 90358464612313 then some 2242129 else none)) else (if p < 92358976690147 then (if p == 92333718500581 then some 8842609 else none) else (if p < 95863289610229 then (if p == 92358976690147 then some 706547 else none) else (if p == 95863289610229 then some 4303109 else none)))) else (if p < 98180939120609 then (if p < 97194921533419 then (if p == 96865296189677 then some 1871669 else none) else (if p == 97194921533419 then some 624961 else none)) else (if p < 98397829861433 then (if p == 98180939120609 then some 1462589 else none) else (if p < 99087424933153 then (if p == 98397829861433 then some 803611 else none) else (if p == 99087424933153 then some 294043 else none))))) else (if p < 103034569297817 then (if p < 102044317793269 then (if p < 101455118204911 then (if p == 100785437365211 then some 1774517 else none) else (if p == 101455118204911 then some 3289631 else none)) else (if p < 102235354609001 then (if p == 102044317793269 then some 1932439 else none) else (if p < 102253773720551 then (if p == 102235354609001 then some 210719 else none) else (if p == 102253773720551 then some 1644451 else none)))) else (if p < 104714896244303 then (if p < 103053407551481 then (if p == 103034569297817 then some 5393173 else none) else (if p < 104138785823741 then (if p == 103053407551481 then some 2785157 else none) else (if p == 104138785823741 then some 2263619 else none))) else (if p < 104954876735461 then (if p == 104714896244303 then some 356113 else none) else (if p < 105175159144441 then (if p == 104954876735461 then some 1111967 else none) else (if p == 105175159144441 then some 66529 else none)))))) else (if p < 113242785348733 then (if p < 111852769958833 then (if p < 105552310959583 then (if p < 105346253193187 then (if p == 105342125905859 then some 578857 else none) else (if p == 105346253193187 then some 490393 else none)) else (if p < 106144547733461 then (if p == 105552310959583 then some 2984263 else none) else (if p < 108256929568453 then (if p == 106144547733461 then some 131617 else none) else (if p == 108256929568453 then some 1183733 else none)))) else (if p < 112858772984609 then (if p < 112150185980893 then (if p == 111852769958833 then some 6622619 else none) else (if p < 112346177470421 then (if p == 112150185980893 then some 328591 else none) else (if p == 112346177470421 then some 222127 else none))) else (if p < 113002183400497 then (if p == 112858772984609 then some 2216861 else none) else (if p < 113228959354151 then (if p == 113002183400497 then some 2707349 else none) else (if p == 113228959354151 then some 1652291 else none))))) else (if p < 115876110674521 then (if p < 114120093106163 then (if p < 113784946879441 then (if p == 113242785348733 then some 972869 else none) else (if p == 113784946879441 then some 725537 else none)) else (if p < 115021894442633 then (if p == 114120093106163 then some 689369 else none) else (if p < 115242415947697 then (if p == 115021894442633 then some 1556773 else none) else (if p == 115242415947697 then some 683071 else none)))) else (if p < 118350441975793 then (if p < 115934669438921 then (if p == 115876110674521 then some 1242067 else none) else (if p < 116788748550121 then (if p == 115934669438921 then some 1812851 else none) else (if p == 116788748550121 then some 390967 else none))) else (if p < 118732307288051 then (if p == 118350441975793 then some 3604301 else none) else (if p < 118746198836333 then (if p == 118732307288051 then some 1691689 else none) else (if p == 118746198836333 then some 192557 else none))))))) else (if p < 132951739274869 then (if p < 127405545337523 then (if p < 123423746063801 then (if p < 120375664255523 then (if p < 120228309272497 then (if p == 119674738685933 then some 4380289 else none) else (if p == 120228309272497 then some 3154631 else none)) else (if p < 121101968451809 then (if p == 120375664255523 then some 518767 else none) else (if p < 121332288647407 then (if p == 121101968451809 then some 9660019 else none) else (if p == 121332288647407 then some 799223 else none)))) else (if p < 126394638004211 then (if p < 123595301444551 then (if p == 123423746063801 then some 651323 else none) else (if p < 124375112880497 then (if p == 123595301444551 then some 262513 else none) else (if p == 124375112880497 then some 7325543 else none))) else (if p < 127063680633817 then (if p == 126394638004211 then some 2843747 else none) else (if p < 127388282605433 then (if p == 127063680633817 then some 1803167 else none) else (if p == 127388282605433 then some 3010093 else none))))) else (if p < 130890730906597 then (if p < 128391501040091 then (if p < 127817707192309 then (if p == 127405545337523 then some 659159 else none) else (if p == 127817707192309 then some 933781 else none)) else (if p < 128401021734893 then (if p == 128391501040091 then some 1495349 else none) else (if p < 130171377024991 then (if p == 128401021734893 then some 336527 else none) else (if p == 130171377024991 then some 511289 else none)))) else (if p < 131916566077409 then (if p < 130893620305379 then (if p == 130890730906597 then some 93487 else none) else (if p < 131198835179933 then (if p == 130893620305379 then some 11416037 else none) else (if p == 131198835179933 then some 415153 else none))) else (if p < 131924534230519 then (if p == 131916566077409 then some 9393779 else none) else (if p < 131940357242839 then (if p == 131924534230519 then some 4610729 else none) else (if p == 131940357242839 then some 940249 else none)))))) else (if p < 142211689101017 then (if p < 135457860842477 then (if p < 134209130933233 then (if p < 132971931769909 then (if p == 132951739274869 then some 1427233 else none) else (if p == 132971931769909 then some 459013 else none)) else (if p < 134209137546581 then (if p == 134209130933233 then some 617959 else none) else (if p < 134458665487477 then (if p == 134209137546581 then some 5934839 else none) else (if p == 134458665487477 then some 2183189 else none)))) else (if p < 138520759107121 then (if p < 137402429472761 then (if p == 135457860842477 then some 7997471 else none) else (if p < 138194569867219 then (if p == 137402429472761 then some 7288759 else none) else (if p == 138194569867219 then some 2989087 else none))) else (if p < 141533565460459 then (if p == 138520759107121 then some 46817 else none) else (if p < 141552806525419 then (if p == 141533565460459 then some 2644981 else none) else (if p == 141552806525419 then some 8574667 else none))))) else (if p < 146441710206041 then (if p < 143313377144813 then (if p < 142666987683809 then (if p == 142211689101017 then some 429827 else none) else (if p == 142666987683809 then some 2264897 else none)) else (if p < 145306794548711 then (if p == 143313377144813 then some 498101 else none) else (if p < 145991801415037 then (if p == 145306794548711 then some 161071 else none) else (if p == 145991801415037 then some 691871 else none)))) else (if p < 148628623155697 then (if p < 147256444189409 then (if p == 146441710206041 then some 475763 else none) else (if p < 147389280194503 then (if p == 147256444189409 then some 3555011 else none) else (if p == 147389280194503 then some 355969 else none))) else (if p < 150508734269419 then (if p == 148628623155697 then some 2798143 else none) else (if p < 153368459550827 then (if p == 150508734269419 then some 1282399 else none) else (if p == 153368459550827 then some 9160519 else none)))))))) else (if p < 214001841949409 then (if p < 171755060488279 then (if p < 159237085839329 then (if p < 156914878337491 then (if p < 154563247079411 then (if p < 154551853946717 then (if p == 154294715162941 then some 2092637 else none) else (if p == 154551853946717 then some 2279467 else none)) else (if p < 156720872841167 then (if p == 154563247079411 then some 4498223 else none) else (if p < 156768904241137 then (if p == 156720872841167 then some 1656229 else none) else (if p == 156768904241137 then some 2756417 else none)))) else (if p < 158011617242909 then (if p < 157072698409723 then (if p == 156914878337491 then some 5997197 else none) else (if p == 157072698409723 then some 1001069 else none)) else (if p < 158309441076623 then (if p == 158011617242909 then some 750571 else none) else (if p < 158309894117351 then (if p == 158309441076623 then some 384017 else none) else (if p == 158309894117351 then some 856571 else none))))) else (if p < 168526798872491 then (if p < 160518895567097 then (if p < 159772782793549 then (if p == 159237085839329 then some 5553173 else none) else (if p == 159772782793549 then some 1283069 else none)) else (if p < 161439724720459 then (if p == 160518895567097 then some 1968983 else none) else (if p < 161765192892683 then (if p == 161439724720459 then some 726689 else none) else (if p == 161765192892683 then some 3598013 else none)))) else (if p < 170629158928357 then (if p < 168534084845417 then (if p == 168526798872491 then some 6826097 else none) else (if p < 170527700287481 then (if p == 168534084845417 then some 238423 else none) else (if p == 170527700287481 then some 40529 else none))) else (if p < 171522464415691 then (if p == 170629158928357 then some 418349 else none) else (if p < 171736951521259 then (if p == 171522464415691 then some 1296929 else none) else (if p == 171736951521259 then some 11216927 else none)))))) else (if p < 191107355320457 then (if p < 179182689583097 then (if p < 172554596914157 then (if p < 171755742166979 then (if p == 171755060488279 then some 168247 else none) else (if p == 171755742166979 then some 748463 else none)) else (if p < 173573986873127 then (if p == 172554596914157 then some 8021863 else none) else (if p < 175911017428459 then (if p == 173573986873127 then some 109133 else none) else (if p == 175911017428459 then some 201337 else none)))) else (if p < 183052527791009 then (if p < 180564211320893 then (if p == 179182689583097 then some 285199 else none) else (if p < 182829931282417 then (if p == 180564211320893 then some 8488031 else none) else (if p == 182829931282417 then some 3570107 else none))) else (if p < 183273443447737 then (if p == 183052527791009 then some 1772401 else none) else (if p < 188930181062611 then (if p == 183273443447737 then some 210317 else none) else (if p == 188930181062611 then some 10065817 else none))))) else (if p < 199709845156807 then (if p < 192081885233113 then (if p < 191726341325719 then (if p == 191107355320457 then some 1263607 else none) else (if p == 191726341325719 then some 9113591 else none)) else (if p < 196341653053409 then (if p == 192081885233113 then some 13564169 else none) else (if p < 198186592894933 then (if p == 196341653053409 then some 4489033 else none) else (if p == 198186592894933 then some 352111 else none)))) else (if p < 202910607820841 then (if p < 201700308729817 then (if p == 199709845156807 then some 2042717 else none) else (if p < 202206506097019 then (if p == 201700308729817 then some 4993897 else none) else (if p == 202206506097019 then some 697511 else none))) else (if p < 206084341825511 then (if p == 202910607820841 then some 9271517 else none) else (if p < 212753876250611 then (if p == 206084341825511 then some 349109 else none) else (if p == 212753876250611 then some 4299739 else none))))))) else (if p < 248213999751997 then (if p < 231723503007721 then (if p < 225735427522519 then (if p < 221135437037561 then (if p < 217262970136741 then (if p == 214001841949409 then some 2020243 else none) else (if p == 217262970136741 then some 1623599 else none)) else (if p < 221620030668649 then (if p == 221135437037561 then some 277603 else none) else (if p < 222959584411633 then (if p == 221620030668649 then some 7114169 else none) else (if p == 222959584411633 then some 4837649 else none)))) else (if p < 229007135539339 then (if p < 226019024442581 then (if p == 225735427522519 then some 733879 else none) else (if p < 228978827591659 then (if p == 226019024442581 then some 4924817 else none) else (if p == 228978827591659 then some 11035897 else none))) else (if p < 230043144850667 then (if p == 229007135539339 then some 8214257 else none) else (if p < 231442734895087 then (if p == 230043144850667 then some 683159 else none) else (if p == 231442734895087 then some 1088987 else none))))) else (if p < 240752281761191 then (if p < 235638635988857 then (if p < 233577055621843 then (if p == 231723503007721 then some 1811141 else none) else (if p == 233577055621843 then some 4132231 else none)) else (if p < 237464237113331 then (if p == 235638635988857 then some 1094887 else none) else (if p < 239349477185837 then (if p == 237464237113331 then some 1589183 else none) else (if p == 239349477185837 then some 411379 else none)))) else (if p < 245205247721417 then (if p < 240783767658487 then (if p == 240752281761191 then some 1516363 else none) else (if p < 242159587080689 then (if p == 240783767658487 then some 2486677 else none) else (if p == 242159587080689 then some 2849983 else none))) else (if p < 246847492127603 then (if p == 245205247721417 then some 2697869 else none) else (if p < 247131019234273 then (if p == 246847492127603 then some 10023371 else none) else (if p == 247131019234273 then some 5274109 else none)))))) else (if p < 257958013355293 then (if p < 254796267257837 then (if p < 252739322675149 then (if p < 248214434348887 then (if p == 248213999751997 then some 224513 else none) else (if p == 248214434348887 then some 2066501 else none)) else (if p < 252806567943143 then (if p == 252739322675149 then some 365797 else none) else (if p < 254794618699757 then (if p == 252806567943143 then some 613013 else none) else (if p == 254794618699757 then some 58757 else none)))) else (if p < 255635950571489 then (if p < 255275618163877 then (if p == 254796267257837 then some 8387993 else none) else (if p < 255635362938859 then (if p == 255275618163877 then some 10508909 else none) else (if p == 255635362938859 then some 1129693 else none))) else (if p < 257573451120329 then (if p == 255635950571489 then some 1370027 else none) else (if p < 257831113377373 then (if p == 257573451120329 then some 13819259 else none) else (if p == 257831113377373 then some 806549 else none))))) else (if p < 279273747840991 then (if p < 270015751535137 then (if p < 258805129470757 then (if p == 257958013355293 then some 243031 else none) else (if p == 258805129470757 then some 750769 else none)) else (if p < 271849979575241 then (if p == 270015751535137 then some 2821601 else none) else (if p < 279241462644733 then (if p == 271849979575241 then some 743669 else none) else (if p == 279241462644733 then some 15040651 else none)))) else (if p < 285310189895659 then (if p < 281147502433753 then (if p == 279273747840991 then some 5149013 else none) else (if p < 284422166914733 then (if p == 281147502433753 then some 367789 else none) else (if p == 284422166914733 then some 912061 else none))) else (if p < 296830198086689 then (if p == 285310189895659 then some 546841 else none) else (if p < 300988930709729 then (if p == 296830198086689 then some 683719 else none) else (if p == 300988930709729 then some 5092229 else none))))))))) else (if p < 594556375103473 then (if p < 421366310174059 then (if p < 343005097696741 then (if p < 316619486134151 then (if p < 306762497261543 then (if p < 303330721620439 then (if p < 303310315192109 then (if p == 303310000605739 then some 11861089 else none) else (if p == 303310315192109 then some 1688161 else none)) else (if p < 304055536363171 then (if p == 303330721620439 then some 891287 else none) else (if p < 304060101401473 then (if p == 304055536363171 then some 736889 else none) else (if p == 304060101401473 then some 8579749 else none)))) else (if p < 314177032573693 then (if p < 312812513233939 then (if p == 306762497261543 then some 1162807 else none) else (if p == 312812513233939 then some 277883 else none)) else (if p < 314183219039303 then (if p == 314177032573693 then some 494899 else none) else (if p < 315007678021583 then (if p == 314183219039303 then some 10219031 else none) else (if p == 315007678021583 then some 14168983 else none))))) else (if p < 331517960296027 then (if p < 317068444434407 then (if p < 316620090181607 then (if p == 316619486134151 then some 2090317 else none) else (if p == 316620090181607 then some 1509701 else none)) else (if p < 321001910525983 then (if p == 317068444434407 then some 253481 else none) else (if p < 321001910526007 then (if p == 321001910525983 then some 493967 else none) else (if p == 321001910526007 then some 2610859 else none)))) else (if p < 339726735661007 then (if p < 334210413884713 then (if p == 331517960296027 then some 8243069 else none) else (if p < 336801661714393 then (if p == 334210413884713 then some 1887409 else none) else (if p == 336801661714393 then some 5772997 else none))) else (if p < 339728356046201 then (if p == 339726735661007 then some 13315039 else none) else (if p < 341055400574963 then (if p == 339728356046201 then some 10305241 else none) else (if p == 341055400574963 then some 3930371 else none)))))) else (if p < 372310668169201 then (if p < 358354991192047 then (if p < 355048460367481 then (if p < 352616409647477 then (if p == 343005097696741 then some 2904203 else none) else (if p == 352616409647477 then some 3032669 else none)) else (if p < 356196242423771 then (if p == 355048460367481 then some 1624309 else none) else (if p < 358118141011933 then (if p == 356196242423771 then some 1301453 else none) else (if p == 358118141011933 then some 375163 else none)))) else (if p < 366345135281143 then (if p < 358365910401011 then (if p == 358354991192047 then some 7047113 else none) else (if p < 358366750912493 then (if p == 358365910401011 then some 18786143 else none) else (if p == 358366750912493 then some 2317501 else none))) else (if p < 366546794041301 then (if p == 366345135281143 then some 2155129 else none) else (if p < 370788821630933 then (if p == 366546794041301 then some 278437 else none) else (if p == 370788821630933 then some 505523 else none))))) else (if p < 387464994409517 then (if p < 382168884805613 then (if p < 372321408955747 then (if p == 372310668169201 then some 7340309 else none) else (if p == 372321408955747 then some 13171841 else none)) else (if p < 382188232349177 then (if p == 382168884805613 then some 1022183 else none) else (if p < 383452682651509 then (if p == 382188232349177 then some 6169859 else none) else (if p == 383452682651509 then some 171029 else none)))) else (if p < 396349749067747 then (if p < 392730685854179 then (if p == 387464994409517 then some 7988923 else none) else (if p < 395775112727009 then (if p == 392730685854179 then some 344207 else none) else (if p == 395775112727009 then some 4007813 else none))) else (if p < 412117521792527 then (if p == 396349749067747 then some 83437 else none) else (if p < 417922327576573 then (if p == 412117521792527 then some 11976247 else none) else (if p == 417922327576573 then some 8921179 else none))))))) else (if p < 494593700852731 then (if p < 460085001422957 then (if p < 429992567304137 then (if p < 422186695262183 then (if p < 421372798959601 then (if p == 421366310174059 then some 7921189 else none) else (if p == 421372798959601 then some 1058723 else none)) else (if p < 422207935227163 then (if p == 422186695262183 then some 6907561 else none) else (if p < 424628141460779 then (if p == 422207935227163 then some 19007299 else none) else (if p == 424628141460779 then some 553549 else none)))) else (if p < 448482602640001 then (if p < 435865564544777 then (if p == 429992567304137 then some 10469299 else none) else (if p < 445560544666777 then (if p == 435865564544777 then some 893939 else none) else (if p == 445560544666777 then some 796571 else none))) else (if p < 452008733601991 then (if p == 448482602640001 then some 899671 else none) else (if p < 460061351610011 then (if p == 452008733601991 then some 14117783 else none) else (if p == 460061351610011 then some 16787669 else none))))) else (if p < 474928474226663 then (if p < 460911487719721 then (if p < 460143804284903 then (if p == 460085001422957 then some 438479 else none) else (if p == 460143804284903 then some 2868067 else none)) else (if p < 466484747305711 then (if p == 460911487719721 then some 3916411 else none) else (if p < 474928316938703 then (if p == 466484747305711 then some 8846753 else none) else (if p == 474928316938703 then some 5801303 else none)))) else (if p < 492461654631701 then (if p < 481537464143863 then (if p == 474928474226663 then some 2437531 else none) else (if p < 488731520042737 then (if p == 481537464143863 then some 1900673 else none) else (if p == 488731520042737 then some 3422987 else none))) else (if p < 492547386321073 then (if p == 492461654631701 then some 2936821 else none) else (if p < 493697815805933 then (if p == 492547386321073 then some 13390621 else none) else (if p == 493697815805933 then some 547999 else none)))))) else (if p < 541721355357473 then (if p < 527698892085319 then (if p < 496338481709041 then (if p < 495640044013117 then (if p == 494593700852731 then some 1659661 else none) else (if p == 495640044013117 then some 472127 else none)) else (if p < 511240190853089 then (if p == 496338481709041 then some 6334997 else none) else (if p < 511270828769269 then (if p == 511240190853089 then some 3744109 else none) else (if p == 511270828769269 then some 1918529 else none)))) else (if p < 532586967320113 then (if p < 527733369077729 then (if p == 527698892085319 then some 13266437 else none) else (if p < 531887735232929 then (if p == 527733369077729 then some 2191247 else none) else (if p == 531887735232929 then some 3395993 else none))) else (if p < 537493443711227 then (if p == 532586967320113 then some 11106281 else none) else (if p < 541692633958793 then (if p == 537493443711227 then some 4213717 else none) else (if p == 541692633958793 then some 1571897 else none))))) else (if p < 562914511163383 then (if p < 557332751703601 then (if p < 541763477231597 then (if p == 541721355357473 then some 3915473 else none) else (if p == 541763477231597 then some 6676331 else none)) else (if p < 557459390306293 then (if p == 557332751703601 then some 3448463 else none) else (if p < 561721734332401 then (if p == 557459390306293 then some 14151299 else none) else (if p == 561721734332401 then some 2531549 else none)))) else (if p < 566213926965319 then (if p < 565009920949303 then (if p == 562914511163383 then some 3267713 else none) else (if p < 566204424931819 then (if p == 565009920949303 then some 11601203 else none) else (if p == 566204424931819 then some 1862023 else none))) else (if p < 586869473542117 then (if p == 566213926965319 then some 3692543 else none) else (if p < 589618316240671 then (if p == 586869473542117 then some 8354807 else none) else (if p == 589618316240671 then some 1353713 else none)))))))) else (if p < 905817410830327 then (if p < 733007790991363 then (if p < 628369496997881 then (if p < 608654079158273 then (if p < 597276517335019 then (if p < 597247163105269 then (if p == 594556375103473 then some 6977213 else none) else (if p == 597247163105269 then some 11544607 else none)) else (if p < 601887638817259 then (if p == 597276517335019 then some 19762199 else none) else (if p < 608639931212023 then (if p == 601887638817259 then some 814337 else none) else (if p == 608639931212023 then some 17548273 else none)))) else (if p < 612275241920609 then (if p < 608654503487111 then (if p == 608654079158273 then some 3903631 else none) else (if p == 608654503487111 then some 2841967 else none)) else (if p < 613446668563577 then (if p == 612275241920609 then some 292837 else none) else (if p < 617178860651767 then (if p == 613446668563577 then some 16225789 else none) else (if p == 617178860651767 then some 2092621 else none))))) else (if p < 694240369827853 then (if p < 641156416208881 then (if p < 638246832832493 then (if p == 628369496997881 then some 748717 else none) else (if p == 638246832832493 then some 1284553 else none)) else (if p < 670571824253041 then (if p == 641156416208881 then some 21810511 else none) else (if p < 680729931538123 then (if p == 670571824253041 then some 4105033 else none) else (if p == 680729931538123 then some 4238579 else none)))) else (if p < 721373852860373 then (if p < 706911862076891 then (if p == 694240369827853 then some 1548577 else none) else (if p < 706915907953973 then (if p == 706911862076891 then some 24366653 else none) else (if p == 706915907953973 then some 507919 else none))) else (if p < 722353344466937 then (if p == 721373852860373 then some 202493 else none) else (if p < 728010315272717 then (if p == 722353344466937 then some 165247 else none) else (if p == 728010315272717 then some 4362313 else none)))))) else (if p < 844318629689851 then (if p < 802641936384019 then (if p < 750553017613303 then (if p < 738865978540003 then (if p == 733007790991363 then some 396709 else none) else (if p == 738865978540003 then some 378533 else none)) else (if p < 758333086105549 then (if p == 750553017613303 then some 290369 else none) else (if p < 785462119948859 then (if p == 758333086105549 then some 6740191 else none) else (if p == 785462119948859 then some 10676077 else none)))) else (if p < 836100912439687 then (if p < 817984305364943 then (if p == 802641936384019 then some 1893173 else none) else (if p < 829256162181059 then (if p == 817984305364943 then some 551489 else none) else (if p == 829256162181059 then some 1243373 else none))) else (if p < 837720792364051 then (if p == 836100912439687 then some 897319 else none) else (if p < 844263869841383 then (if p == 837720792364051 then some 1798207 else none) else (if p == 844263869841383 then some 899179 else none))))) else (if p < 867804467443819 then (if p < 844418487668731 then (if p < 844321850392567 then (if p == 844318629689851 then some 5124173 else none) else (if p == 844321850392567 then some 25967867 else none)) else (if p < 849263808190019 then (if p == 844418487668731 then some 3154477 else none) else (if p < 851009114800121 then (if p == 849263808190019 then some 773249 else none) else (if p == 851009114800121 then some 146059 else none)))) else (if p < 886206371986597 then (if p < 870702202196947 then (if p == 867804467443819 then some 10416977 else none) else (if p < 875924189826613 then (if p == 870702202196947 then some 2680133 else none) else (if p == 875924189826613 then some 2579009 else none))) else (if p < 895913447915489 then (if p == 886206371986597 then some 8339819 else none) else (if p < 897151676710897 then (if p == 895913447915489 then some 12299863 else none) else (if p == 897151676710897 then some 3364579 else none))))))) else (if p < 1141344587857909 then (if p < 970679494648847 then (if p < 949970782711283 then (if p < 922884895408081 then (if p < 921912091869157 then (if p == 905817410830327 then some 479489 else none) else (if p == 921912091869157 then some 1774691 else none)) else (if p < 938189846118739 then (if p == 922884895408081 then some 6286507 else none) else (if p < 946912789383217 then (if p == 938189846118739 then some 491357 else none) else (if p == 946912789383217 then some 1686701 else none)))) else (if p < 963061759082491 then (if p < 954120551646961 then (if p == 949970782711283 then some 16808221 else none) else (if p < 954196643017351 then (if p == 954120551646961 then some 4115297 else none) else (if p == 954196643017351 then some 384673 else none))) else (if p < 970470900993017 then (if p == 963061759082491 then some 12365153 else none) else (if p < 970658309209487 then (if p == 970470900993017 then some 3248213 else none) else (if p == 970658309209487 then some 7424723 else none))))) else (if p < 1019144099069903 then (if p < 992732435088673 then (if p < 987259554628091 then (if p == 970679494648847 then some 686639 else none) else (if p == 987259554628091 then some 331547 else none)) else (if p < 1011124473592549 then (if p == 992732435088673 then some 1204561 else none) else (if p < 1011207704149991 then (if p == 1011124473592549 then some 3515063 else none) else (if p == 1011207704149991 then some 315697 else none)))) else (if p < 1027079202871247 then (if p < 1019239486255091 then (if p == 1019144099069903 then some 6613027 else none) else (if p < 1025314246319863 then (if p == 1019239486255091 then some 13337561 else none) else (if p == 1025314246319863 then some 2403127 else none))) else (if p < 1090711101374431 then (if p == 1027079202871247 then some 8085503 else none) else (if p < 1134823690770697 then (if p == 1090711101374431 then some 29647679 else none) else (if p == 1134823690770697 then some 188417 else none)))))) else (if p < 1306137510099371 then (if p < 1217463815499257 then (if p < 1189001448914887 then (if p < 1153240978217147 then (if p == 1141344587857909 then some 188711 else none) else (if p == 1153240978217147 then some 630607 else none)) else (if p < 1189029292356821 then (if p == 1189001448914887 then some 21499619 else none) else (if p < 1189112733220201 then (if p == 1189029292356821 then some 382061 else none) else (if p == 1189112733220201 then some 24587699 else none)))) else (if p < 1284013764345847 then (if p < 1264026440957923 then (if p == 1217463815499257 then some 650401 else none) else (if p < 1266466369525241 then (if p == 1264026440957923 then some 565319 else none) else (if p == 1266466369525241 then some 2802347 else none))) else (if p < 1301706701165729 then (if p == 1284013764345847 then some 1735043 else none) else (if p < 1306107727189021 then (if p == 1301706701165729 then some 2577079 else none) else (if p == 1306107727189021 then some 4446461 else none))))) else (if p < 1358996371297783 then (if p < 1347409980424153 then (if p < 1339648760911291 then (if p == 1306137510099371 then some 32626049 else none) else (if p == 1339648760911291 then some 1316099 else none)) else (if p < 1348379212459001 then (if p == 1347409980424153 then some 3700261 else none) else (if p < 1348379212742647 then (if p == 1348379212459001 then some 745517 else none) else (if p == 1348379212742647 then some 12432053 else none)))) else (if p < 1409737759776733 then (if p < 1369439819569277 then (if p == 1358996371297783 then some 25433461 else none) else (if p < 1396207310602219 then (if p == 1369439819569277 then some 12942473 else none) else (if p == 1396207310602219 then some 1689049 else none))) else (if p < 1413754489552913 then (if p == 1409737759776733 then some 5099683 else none) else (if p < 1418348524994539 then (if p == 1413754489552913 then some 29704261 else none) else (if p == 1418348524994539 then some 3741047 else none)))))))))) else (if p < 12842197833470539 then (if p < 3770214584357357 then (if p < 2166762896050553 then (if p < 1876382544033259 then (if p < 1625178513604571 then (if p < 1528868972593133 then (if p < 1469411085289001 then (if p < 1466187569254897 then (if p == 1444570876486631 then some 1303151 else none) else (if p == 1466187569254897 then some 8209571 else none)) else (if p < 1498004632109761 then (if p == 1469411085289001 then some 725999 else none) else (if p < 1521599828030059 then (if p == 1498004632109761 then some 2798093 else none) else (if p == 1521599828030059 then some 324791 else none)))) else (if p < 1549939338559483 then (if p < 1548006071294803 then (if p == 1528868972593133 then some 10928843 else none) else (if p == 1548006071294803 then some 1396429 else none)) else (if p < 1554812506828939 then (if p == 1549939338559483 then some 1280173 else none) else (if p < 1598374917278413 then (if p == 1554812506828939 then some 1233539 else none) else (if p == 1598374917278413 then some 5887381 else none))))) else (if p < 1701782262718457 then (if p < 1662249131308373 then (if p < 1648674635464697 then (if p == 1625178513604571 then some 14899007 else none) else (if p == 1648674635464697 then some 3227989 else none)) else (if p < 1675442117410783 then (if p == 1662249131308373 then some 1458817 else none) else (if p < 1685274863539441 then (if p == 1675442117410783 then some 3508957 else none) else (if p == 1685274863539441 then some 252887 else none)))) else (if p < 1829475679040203 then (if p < 1701986785446137 then (if p == 1701782262718457 then some 250403 else none) else (if p < 1772962498962349 then (if p == 1701986785446137 then some 3492413 else none) else (if p == 1772962498962349 then some 1606081 else none))) else (if p < 1840548208002011 then (if p == 1829475679040203 then some 7210759 else none) else (if p < 1851536581955303 then (if p == 1840548208002011 then some 2299571 else none) else (if p == 1851536581955303 then some 42247187 else none)))))) else (if p < 1985699033149873 then (if p < 1908511426147213 then (if p < 1899713293383077 then (if p < 1884872380916687 then (if p == 1876382544033259 then some 4162321 else none) else (if p == 1884872380916687 then some 436627 else none)) else (if p < 1899840128234057 then (if p == 1899713293383077 then some 409753 else none) else (if p < 1902096311857549 then (if p == 1899840128234057 then some 7851043 else none) else (if p == 1902096311857549 then some 1568563 else none)))) else (if p < 1926157682148851 then (if p < 1908744669568981 then (if p == 1908511426147213 then some 11758519 else none) else (if p < 1910856968134643 then (if p == 1908744669568981 then some 211811 else none) else (if p == 1910856968134643 then some 1085719 else none))) else (if p < 1937414994903019 then (if p == 1926157682148851 then some 767111 else none) else (if p < 1970069286900721 then (if p == 1937414994903019 then some 8714071 else none) else (if p == 1970069286900721 then some 941557 else none))))) else (if p < 2054420258144237 then (if p < 2022415408299983 then (if p < 1986329294405587 then (if p == 1985699033149873 then some 1200491 else none) else (if p == 1986329294405587 then some 638999 else none)) else (if p < 2038479005343707 then (if p == 2022415408299983 then some 7579973 else none) else (if p < 2045075476315889 then (if p == 2038479005343707 then some 274697 else none) else (if p == 2045075476315889 then some 7207141 else none)))) else (if p < 2110792548195829 then (if p < 2066449901835127 then (if p == 2054420258144237 then some 34765453 else none) else (if p < 2070457486409701 then (if p == 2066449901835127 then some 5396563 else none) else (if p == 2070457486409701 then some 3585389 else none))) else (if p < 2127168388792289 then (if p == 2110792548195829 then some 1308077 else none) else (if p < 2127538767759059 then (if p == 2127168388792289 then some 10912007 else none) else (if p == 2127538767759059 then some 5961259 else none))))))) else (if p < 2814219629214689 then (if p < 2552744606846957 then (if p < 2264712868286833 then (if p < 2208366295552741 then (if p < 2183999287973597 then (if p == 2166762896050553 then some 1848337 else none) else (if p == 2183999287973597 then some 1691867 else none)) else (if p < 2211121893212129 then (if p == 2208366295552741 then some 798647 else none) else (if p < 2251517285914783 then (if p == 2211121893212129 then some 547901 else none) else (if p == 2251517285914783 then some 565937 else none)))) else (if p < 2524203819466607 then (if p < 2321858517141481 then (if p == 2264712868286833 then some 15355187 else none) else (if p < 2378098492323413 then (if p == 2321858517141481 then some 268487 else none) else (if p == 2378098492323413 then some 3967627 else none))) else (if p < 2528197039242229 then (if p == 2524203819466607 then some 10890977 else none) else (if p < 2532961928871911 then (if p == 2528197039242229 then some 49235827 else none) else (if p == 2532961928871911 then some 741721 else none))))) else (if p < 2717658365539001 then (if p < 2633044737695621 then (if p < 2590428936666793 then (if p == 2552744606846957 then some 24155051 else none) else (if p == 2590428936666793 then some 672443 else none)) else (if p < 2705464637552419 then (if p == 2633044737695621 then some 1343519 else none) else (if p < 2715336204877801 then (if p == 2705464637552419 then some 5433577 else none) else (if p == 2715336204877801 then some 1237309 else none)))) else (if p < 2726757211914859 then (if p < 2717826850735613 then (if p == 2717658365539001 then some 5612819 else none) else (if p < 2722940542776037 then (if p == 2717826850735613 then some 580031 else none) else (if p == 2722940542776037 then some 588361 else none))) else (if p < 2744038164701131 then (if p == 2726757211914859 then some 3984791 else none) else (if p < 2798662512292091 then (if p == 2744038164701131 then some 27694031 else none) else (if p == 2798662512292091 then some 22250087 else none)))))) else (if p < 3134430474403819 then (if p < 2932374349599701 then (if p < 2888843583108137 then (if p < 2827308573130697 then (if p == 2814219629214689 then some 12258091 else none) else (if p == 2827308573130697 then some 239287 else none)) else (if p < 2907442672954321 then (if p == 2888843583108137 then some 206939 else none) else (if p < 2931599588095897 then (if p == 2907442672954321 then some 8637929 else none) else (if p == 2931599588095897 then some 7234483 else none)))) else (if p < 3019254317105053 then (if p < 2932389121166833 then (if p == 2932374349599701 then some 978217 else none) else (if p < 3019254255066097 then (if p == 2932389121166833 then some 19995359 else none) else (if p == 3019254255066097 then some 18373763 else none))) else (if p < 3099878283804647 then (if p == 3019254317105053 then some 11047121 else none) else (if p < 3120016224564403 then (if p == 3099878283804647 then some 41154067 else none) else (if p == 3120016224564403 then some 960293 else none))))) else (if p < 3351285073944761 then (if p < 3297684303839213 then (if p < 3184930711142539 then (if p == 3134430474403819 then some 3353621 else none) else (if p == 3184930711142539 then some 3329761 else none)) else (if p < 3350884232740831 then (if p == 3297684303839213 then some 1712237 else none) else (if p < 3351284970971087 then (if p == 3350884232740831 then some 71413 else none) else (if p == 3351284970971087 then some 300191 else none)))) else (if p < 3396868830597089 then (if p < 3370260591936929 then (if p == 3351285073944761 then some 33871457 else none) else (if p < 3370692347162869 then (if p == 3370260591936929 then some 49440241 else none) else (if p == 3370692347162869 then some 33654601 else none))) else (if p < 3397490866913239 then (if p == 3396868830597089 then some 4185971 else none) else (if p < 3681145753454573 then (if p == 3397490866913239 then some 8447977 else none) else (if p == 3681145753454573 then some 146059 else none)))))))) else (if p < 6754568364827897 then (if p < 5084463545413613 then (if p < 4222092438405109 then (if p < 3999034384187347 then (if p < 3799904933117933 then (if p < 3799563176705993 then (if p == 3770214584357357 then some 217363 else none) else (if p == 3799563176705993 then some 19665053 else none)) else (if p < 3881898407706497 then (if p == 3799904933117933 then some 11905679 else none) else (if p < 3970825279676401 then (if p == 3881898407706497 then some 12873197 else none) else (if p == 3970825279676401 then some 6848833 else none)))) else (if p < 4090127890698229 then (if p < 4044830514347773 then (if p == 3999034384187347 then some 486313 else none) else (if p == 4044830514347773 then some 33500969 else none)) else (if p < 4189127315952619 then (if p == 4090127890698229 then some 192833 else none) else (if p < 4221860661104609 then (if p == 4189127315952619 then some 462653 else none) else (if p == 4221860661104609 then some 10869227 else none))))) else (if p < 4608047303360467 then (if p < 4333777915871213 then (if p < 4313220364380139 then (if p == 4222092438405109 then some 62646473 else none) else (if p == 4313220364380139 then some 839483 else none)) else (if p < 4395942270124007 then (if p == 4333777915871213 then some 1359179 else none) else (if p < 4494255120701419 then (if p == 4395942270124007 then some 4351547 else none) else (if p == 4494255120701419 then some 4664279 else none)))) else (if p < 5065902115688207 then (if p < 4613914108439387 then (if p == 4608047303360467 then some 47231179 else none) else (if p < 4834659046410209 then (if p == 4613914108439387 then some 1618957 else none) else (if p == 4834659046410209 then some 2654117 else none))) else (if p < 5066534267387897 then (if p == 5065902115688207 then some 321779 else none) else (if p < 5066539615125497 then (if p == 5066534267387897 then some 4454741 else none) else (if p == 5066539615125497 then some 757993 else none)))))) else (if p < 5823998101262927 then (if p < 5435301077987707 then (if p < 5253878404612081 then (if p < 5224542238000103 then (if p == 5084463545413613 then some 3630793 else none) else (if p == 5224542238000103 then some 1406593 else none)) else (if p < 5265384291350003 then (if p == 5253878404612081 then some 7081337 else none) else (if p < 5295247996902961 then (if p == 5265384291350003 then some 732197 else none) else (if p == 5295247996902961 then some 16406963 else none)))) else (if p < 5488751570059237 then (if p < 5445863698609177 then (if p == 5435301077987707 then some 12447601 else none) else (if p < 5488071092992357 then (if p == 5445863698609177 then some 7102367 else none) else (if p == 5488071092992357 then some 2437717 else none))) else (if p < 5499335105627101 then (if p == 5488751570059237 then some 22079579 else none) else (if p < 5770754772071281 then (if p == 5499335105627101 then some 6457621 else none) else (if p == 5770754772071281 then some 476981 else none))))) else (if p < 6283700868218819 then (if p < 6134466309624929 then (if p < 5924323395219401 then (if p == 5823998101262927 then some 6488267 else none) else (if p == 5924323395219401 then some 23326213 else none)) else (if p < 6143759808987121 then (if p == 6134466309624929 then some 8039183 else none) else (if p < 6283688883010589 then (if p == 6143759808987121 then some 8170189 else none) else (if p == 6283688883010589 then some 58873387 else none)))) else (if p < 6530687550496859 then (if p < 6332800421007329 then (if p == 6283700868218819 then some 66946921 else none) else (if p < 6333138563228129 then (if p == 6332800421007329 then some 1586111 else none) else (if p == 6333138563228129 then some 4607431 else none))) else (if p < 6530779381912561 then (if p == 6530687550496859 then some 1092601 else none) else (if p < 6544247507463503 then (if p == 6530779381912561 then some 38911139 else none) else (if p == 6544247507463503 then some 2711747 else none))))))) else (if p < 9286660582365641 then (if p < 8022021525471193 then (if p < 7247932466200567 then (if p < 6808175996018093 then (if p < 6754987121049773 then (if p == 6754568364827897 then some 30868183 else none) else (if p == 6754987121049773 then some 16446301 else none)) else (if p < 7121482480091101 then (if p == 6808175996018093 then some 111779 else none) else (if p < 7223018276782019 then (if p == 7121482480091101 then some 104579 else none) else (if p == 7223018276782019 then some 22990663 else none)))) else (if p < 7765297112285177 then (if p < 7705043695112671 then (if p == 7247932466200567 then some 3901981 else none) else (if p < 7764744672894863 then (if p == 7705043695112671 then some 1389383 else none) else (if p == 7764744672894863 then some 33260699 else none))) else (if p < 7899119754412013 then (if p == 7765297112285177 then some 46144471 else none) else (if p < 7959339251813413 then (if p == 7899119754412013 then some 640193 else none) else (if p == 7959339251813413 then some 1370449 else none))))) else (if p < 8735337075769307 then (if p < 8153933134430183 then (if p < 8150655400438819 then (if p == 8022021525471193 then some 5880437 else none) else (if p == 8150655400438819 then some 13143197 else none)) else (if p < 8186024952201181 then (if p == 8153933134430183 then some 448207 else none) else (if p < 8508911313592289 then (if p == 8186024952201181 then some 3218399 else none) else (if p == 8508911313592289 then some 36170767 else none)))) else (if p < 9007128387715063 then (if p < 8775640485583339 then (if p == 8735337075769307 then some 1410887 else none) else (if p < 9006649498853371 then (if p == 8775640485583339 then some 47210621 else none) else (if p == 9006649498853371 then some 549623 else none))) else (if p < 9025124807762101 then (if p == 9007128387715063 then some 24700649 else none) else (if p < 9059975808655339 then (if p == 9025124807762101 then some 5707237 else none) else (if p == 9059975808655339 then some 7334291 else none)))))) else (if p < 10848862126732181 then (if p < 10210958951897357 then (if p < 10053857618952143 then (if p < 9512846860769041 then (if p == 9286660582365641 then some 2374439 else none) else (if p == 9512846860769041 then some 51647303 else none)) else (if p < 10133066345374451 then (if p == 10053857618952143 then some 18492347 else none) else (if p < 10210644316232027 then (if p == 10133066345374451 then some 3849437 else none) else (if p == 10210644316232027 then some 1150769 else none)))) else (if p < 10530768582700007 then (if p < 10280706875265433 then (if p == 10210958951897357 then some 872563 else none) else (if p < 10332293358423019 then (if p == 10280706875265433 then some 497969 else none) else (if p == 10332293358423019 then some 40367399 else none))) else (if p < 10682284831305277 then (if p == 10530768582700007 then some 73485001 else none) else (if p < 10777954330550233 then (if p == 10682284831305277 then some 358903 else none) else (if p == 10777954330550233 then some 1855933 else none))))) else (if p < 11408332631258341 then (if p < 10976591479779301 then (if p < 10871888325967883 then (if p == 10848862126732181 then some 35875111 else none) else (if p == 10871888325967883 then some 5972653 else none)) else (if p < 10992322691350619 then (if p == 10976591479779301 then some 1305869 else none) else (if p < 11346524291769619 then (if p == 10992322691350619 then some 102602807 else none) else (if p == 11346524291769619 then some 23570429 else none)))) else (if p < 12230899692208121 then (if p < 11556807223122443 then (if p == 11408332631258341 then some 6820721 else none) else (if p < 12191523370040881 then (if p == 11556807223122443 then some 399781 else none) else (if p == 12191523370040881 then some 5145949 else none))) else (if p < 12479736593268691 then (if p == 12230899692208121 then some 28288639 else none) else (if p < 12496327127838797 then (if p == 12479736593268691 then some 20454857 else none) else (if p == 12496327127838797 then some 3984971 else none))))))))) else (if p < 61555111246530481 then (if p < 30161743345492973 then (if p < 17587684113317363 then (if p < 14724599924883437 then (if p < 13509974248280057 then (if p < 13405149605271607 then (if p < 13001333747613641 then (if p == 12842197833470539 then some 299683 else none) else (if p == 13001333747613641 then some 19905133 else none)) else (if p < 13482769388666869 then (if p == 13405149605271607 then some 896557 else none) else (if p < 13509651052036063 then (if p == 13482769388666869 then some 8829571 else none) else (if p == 13509651052036063 then some 103983289 else none)))) else (if p < 14492148190392143 then (if p < 13527245888507149 then (if p == 13509974248280057 then some 846343 else none) else (if p == 13527245888507149 then some 92439023 else none)) else (if p < 14495961293848543 then (if p == 14492148190392143 then some 101298409 else none) else (if p < 14609425559587721 then (if p == 14495961293848543 then some 14160623 else none) else (if p == 14609425559587721 then some 13736797 else none))))) else (if p < 16043946962577433 then (if p < 15674815761481133 then (if p < 15407210017737221 then (if p == 14724599924883437 then some 1077413 else none) else (if p == 15407210017737221 then some 41007793 else none)) else (if p < 15762444614081521 then (if p == 15674815761481133 then some 491081 else none) else (if p < 15885683149300621 then (if p == 15762444614081521 then some 10256089 else none) else (if p == 15885683149300621 then some 3349273 else none)))) else (if p < 17315040931608583 then (if p < 16532686277963773 then (if p == 16043946962577433 then some 13966219 else none) else (if p < 16886243761028419 then (if p == 16532686277963773 then some 6767153 else none) else (if p == 16886243761028419 then some 29126249 else none))) else (if p < 17337099338615753 then (if p == 17315040931608583 then some 1037411 else none) else (if p < 17356009245696349 then (if p == 17337099338615753 then some 8878049 else none) else (if p == 17356009245696349 then some 26214151 else none)))))) else (if p < 23643898032685027 then (if p < 20827211094835619 then (if p < 18154577652084703 then (if p < 18116348216442859 then (if p == 17587684113317363 then some 28970083 else none) else (if p == 18116348216442859 then some 608611 else none)) else (if p < 18599272062713807 then (if p == 18154577652084703 then some 5517833 else none) else (if p < 20545433797525633 then (if p == 18599272062713807 then some 161771 else none) else (if p == 20545433797525633 then some 184007 else none)))) else (if p < 23456144904620161 then (if p < 21572424566831603 then (if p == 20827211094835619 then some 3056387 else none) else (if p < 22904932835255281 then (if p == 21572424566831603 then some 265787 else none) else (if p == 22904932835255281 then some 141126313 else none))) else (if p < 23459135345392753 then (if p == 23456144904620161 then some 15447409 else none) else (if p < 23643711313272007 then (if p == 23459135345392753 then some 15259579 else none) else (if p == 23643711313272007 then some 7478743 else none))))) else (if p < 26177069754875891 then (if p < 25131671680454489 then (if p < 24962544271616467 then (if p == 23643898032685027 then some 25995859 else none) else (if p == 24962544271616467 then some 1364731 else none)) else (if p < 25332671336939489 then (if p == 25131671680454489 then some 6414391 else none) else (if p < 25367883890551537 then (if p == 25332671336939489 then some 662591 else none) else (if p == 25367883890551537 then some 85313 else none)))) else (if p < 27604610899246327 then (if p < 26177172834091001 then (if p == 26177069754875891 then some 1910323 else none) else (if p < 26807193198133223 then (if p == 26177172834091001 then some 4921043 else none) else (if p == 26807193198133223 then some 1462337 else none))) else (if p < 29218365725737987 then (if p == 27604610899246327 then some 33311 else none) else (if p < 29897518705274131 then (if p == 29218365725737987 then some 1454399 else none) else (if p == 29897518705274131 then some 4052941 else none))))))) else (if p < 43434983074824167 then (if p < 36692409320109161 then (if p < 35186838473743921 then (if p < 32615912297201657 then (if p < 30573594896400371 then (if p == 30161743345492973 then some 1499779 else none) else (if p == 30573594896400371 then some 1303069 else none)) else (if p < 33974453074175149 then (if p == 32615912297201657 then some 19640759 else none) else (if p < 34040749605644189 then (if p == 33974453074175149 then some 1342181 else none) else (if p == 34040749605644189 then some 107304293 else none)))) else (if p < 35742924264177631 then (if p < 35461111898159681 then (if p == 35186838473743921 then some 1422523 else none) else (if p < 35465732208810581 then (if p == 35461111898159681 then some 3420821 else none) else (if p == 35465732208810581 then some 48200003 else none))) else (if p < 36024261533433847 then (if p == 35742924264177631 then some 315437 else none) else (if p < 36571857011988521 then (if p == 36024261533433847 then some 164888509 else none) else (if p == 36571857011988521 then some 32845781 else none))))) else (if p < 40215657793990631 then (if p < 38047198685577073 then (if p < 37488981383516393 then (if p == 36692409320109161 then some 2070839 else none) else (if p == 37488981383516393 then some 801277 else none)) else (if p < 38051609140887593 then (if p == 38047198685577073 then some 691181 else none) else (if p < 38517988315421729 then (if p == 38051609140887593 then some 51054329 else none) else (if p == 38517988315421729 then some 47724739 else none)))) else (if p < 40769343689010179 then (if p < 40387261111466483 then (if p == 40215657793990631 then some 1653739 else none) else (if p < 40532274139103183 then (if p == 40387261111466483 then some 52121 else none) else (if p == 40532274139103183 then some 14840369 else none))) else (if p < 41123216986596313 then (if p == 40769343689010179 then some 129577229 else none) else (if p < 42453501309889511 then (if p == 41123216986596313 then some 8107787 else none) else (if p == 42453501309889511 then some 2592209 else none)))))) else (if p < 50665396151255009 then (if p < 47287705893019633 then (if p < 45237009081351761 then (if p < 43484585366913007 then (if p == 43434983074824167 then some 51011981 else none) else (if p == 43484585366913007 then some 3801173 else none)) else (if p < 45240220894813613 then (if p == 45237009081351761 then some 125551 else none) else (if p < 47287434605494243 then (if p == 45240220894813613 then some 723661 else none) else (if p == 47287434605494243 then some 82697033 else none)))) else (if p < 48920158537777133 then (if p < 47391210948202361 then (if p == 47287705893019633 then some 890221 else none) else (if p < 47657141051314801 then (if p == 47391210948202361 then some 2567351 else none) else (if p == 47657141051314801 then some 1047373 else none))) else (if p < 49081909142814689 then (if p == 48920158537777133 then some 34226651 else none) else (if p < 49146520863244243 then (if p == 49081909142814689 then some 26335999 else none) else (if p == 49146520863244243 then some 19742059 else none))))) else (if p < 58504330251451549 then (if p < 54464977845092327 then (if p < 54042665637669881 then (if p == 50665396151255009 then some 151847 else none) else (if p == 54042665637669881 then some 80059303 else none)) else (if p < 56103348935117053 then (if p == 54464977845092327 then some 11770397 else none) else (if p < 58438255728324077 then (if p == 56103348935117053 then some 40201157 else none) else (if p == 58438255728324077 then some 208272847 else none)))) else (if p < 61072020149174257 then (if p < 60315801183308987 then (if p == 58504330251451549 then some 1740379 else none) else (if p < 60798479005310957 then (if p == 60315801183308987 then some 1355933 else none) else (if p == 60798479005310957 then some 1425371 else none))) else (if p < 61154369345471459 then (if p == 61072020149174257 then some 6125243 else none) else (if p < 61273467065977307 then (if p == 61154369345471459 then some 519803 else none) else (if p == 61273467065977307 then some 39735571 else none)))))))) else (if p < 223418998272793549 then (if p < 108085331275339763 then (if p < 82176881121030127 then (if p < 67553865561456619 then (if p < 63674430637789753 then (if p < 61640820876378103 then (if p == 61555111246530481 then some 799333 else none) else (if p == 61640820876378103 then some 3028321 else none)) else (if p < 64713951784972967 then (if p == 63674430637789753 then some 26171921 else none) else (if p < 64931395241994179 then (if p == 64713951784972967 then some 1355863 else none) else (if p == 64931395241994179 then some 2894911 else none)))) else (if p < 76011220380942293 then (if p < 68081499211288379 then (if p == 67553865561456619 then some 2188807 else none) else (if p < 72312163536833503 then (if p == 68081499211288379 then some 73225153 else none) else (if p == 72312163536833503 then some 2938357 else none))) else (if p < 81529586390400991 then (if p == 76011220380942293 then some 7840561 else none) else (if p < 82075702648511431 then (if p == 81529586390400991 then some 4475567 else none) else (if p == 82075702648511431 then some 578251 else none))))) else (if p < 90484759835583353 then (if p < 85616297845456853 then (if p < 82246444425140773 then (if p == 82176881121030127 then some 518101 else none) else (if p == 82246444425140773 then some 12608353 else none)) else (if p < 86285269046630623 then (if p == 85616297845456853 then some 2633563 else none) else (if p < 87656916592705517 then (if p == 86285269046630623 then some 14327389 else none) else (if p == 87656916592705517 then some 1239529 else none)))) else (if p < 99837891643405651 then (if p < 90489548072550349 then (if p == 90484759835583353 then some 10486871 else none) else (if p < 99527388382764619 then (if p == 90489548072550349 then some 6811741 else none) else (if p == 99527388382764619 then some 7900679 else none))) else (if p < 104708279019503603 then (if p == 99837891643405651 then some 24669089 else none) else (if p < 104708691336364007 then (if p == 104708279019503603 then some 29939639 else none) else (if p == 104708691336364007 then some 2051111 else none)))))) else (if p < 165326862779637739 then (if p < 142988158894587871 then (if p < 126201392777429117 then (if p < 123265321681545191 then (if p == 108085331275339763 then some 349871 else none) else (if p == 123265321681545191 then some 1185089 else none)) else (if p < 127085707706761201 then (if p == 126201392777429117 then some 136814387 else none) else (if p < 139611588448485343 then (if p == 127085707706761201 then some 18125801 else none) else (if p == 139611588448485343 then some 212461867 else none)))) else (if p < 160862948988813263 then (if p < 142989015405035581 then (if p == 142988158894587871 then some 4228993 else none) else (if p < 144959325192852619 then (if p == 142989015405035581 then some 18564163 else none) else (if p == 144959325192852619 then some 18323303 else none))) else (if p < 161784879462432419 then (if p == 160862948988813263 then some 818689 else none) else (if p < 164365455543368671 then (if p == 161784879462432419 then some 3190183 else none) else (if p == 164365455543368671 then some 11112943 else none))))) else (if p < 178714280449799659 then (if p < 168884610216755149 then (if p < 167565571863347149 then (if p == 165326862779637739 then some 110366551 else none) else (if p == 167565571863347149 then some 1565287 else none)) else (if p < 168884653837465549 then (if p == 168884610216755149 then some 972329 else none) else (if p < 175854711482317459 then (if p == 168884653837465549 then some 1858309 else none) else (if p == 175854711482317459 then some 48315647 else none)))) else (if p < 196609884509175763 then (if p < 180142092628794859 then (if p == 178714280449799659 then some 1805767 else none) else (if p < 189150763442765767 then (if p == 180142092628794859 then some 1062073 else none) else (if p == 189150763442765767 then some 4183651 else none))) else (if p < 209414957196914681 then (if p == 196609884509175763 then some 11492219 else none) else (if p < 216144538586579111 then (if p == 209414957196914681 then some 266353 else none) else (if p == 216144538586579111 then some 203122327 else none))))))) else (if p < 1807809260591507149 then (if p < 617196918303284701 then (if p < 504398212618252231 then (if p < 304414582904990501 then (if p < 260907512079983597 then (if p == 223418998272793549 then some 20703439 else none) else (if p == 260907512079983597 then some 763621 else none)) else (if p < 305805121111982059 then (if p == 304414582904990501 then some 59480081 else none) else (if p < 432461871560261623 then (if p == 305805121111982059 then some 1432243 else none) else (if p == 432461871560261623 then some 516407 else none)))) else (if p < 555145633556488153 then (if p < 543543573191051149 then (if p == 504398212618252231 then some 5126183 else none) else (if p < 554726712533192117 then (if p == 543543573191051149 then some 184669 else none) else (if p == 554726712533192117 then some 361684097 else none))) else (if p < 571956061620142327 then (if p == 555145633556488153 then some 23354983 else none) else (if p < 595174008766660601 then (if p == 571956061620142327 then some 50457427 else none) else (if p == 595174008766660601 then some 513361963 else none))))) else (if p < 872568884455014349 then (if p < 698049857323048939 then (if p < 672771266446360531 then (if p == 617196918303284701 then some 81298411 else none) else (if p == 672771266446360531 then some 205949 else none)) else (if p < 821900661342115819 then (if p == 698049857323048939 then some 258527 else none) else (if p < 869563555558850539 then (if p == 821900661342115819 then some 14678119 else none) else (if p == 869563555558850539 then some 431571869 else none)))) else (if p < 1435431547472026597 then (if p < 1089306065059184579 then (if p == 872568884455014349 then some 778991977 else none) else (if p < 1171175555829071833 then (if p == 1089306065059184579 then some 324485731 else none) else (if p == 1171175555829071833 then some 8348299 else none))) else (if p < 1590872149320526291 then (if p == 1435431547472026597 then some 959554573 else none) else (if p < 1735496890167846863 then (if p == 1590872149320526291 then some 235587293 else none) else (if p == 1735496890167846863 then some 9700039 else none)))))) else (if p < 6849347464591048661 then (if p < 2629771090708291687 then (if p < 2054751653355289549 then (if p < 2024746371862488007 then (if p == 1807809260591507149 then some 118613531 else none) else (if p == 2024746371862488007 then some 91345937 else none)) else (if p < 2435136780544176337 then (if p == 2054751653355289549 then some 1892911 else none) else (if p < 2626196715859591153 then (if p == 2435136780544176337 then some 1559611 else none) else (if p == 2626196715859591153 then some 800171 else none)))) else (if p < 3768814050768839627 then (if p < 2904816173480673259 then (if p == 2629771090708291687 then some 1202881 else none) else (if p < 3376538634676617197 then (if p == 2904816173480673259 then some 96329 else none) else (if p == 3376538634676617197 then some 429281 else none))) else (if p < 5218150244023235009 then (if p == 3768814050768839627 then some 906557669 else none) else (if p < 6197028658439520217 then (if p == 5218150244023235009 then some 362039771 else none) else (if p == 6197028658439520217 then some 33203627 else none))))) else (if p < 25592477957813895143 then (if p < 7653287024567411347 then (if p < 6917093621785165913 then (if p == 6849347464591048661 then some 12537719 else none) else (if p == 6917093621785165913 then some 316758509 else none)) else (if p < 7878590147578773461 then (if p == 7653287024567411347 then some 151758791 else none) else (if p < 10051965150109779641 then (if p == 7878590147578773461 then some 63901399 else none) else (if p == 10051965150109779641 then some 2114796713 else none)))) else (if p < 55660269243729834209 then (if p < 33506550500365932139 then (if p == 25592477957813895143 then some 4901971 else none) else (if p < 40207860600439118567 then (if p == 33506550500365932139 then some 1132015331 else none) else (if p == 40207860600439118567 then some 14731991 else none))) else (if p < 83009713775943745487 then (if p == 55660269243729834209 then some 707429 else none) else (if p < 100188484638713701577 then (if p == 83009713775943745487 then some 290497159 else none) else (if p == 100188484638713701577 then some 1155259141 else none))))))))))))

def findHint (p : Nat) := baseHint p

def glue : List ℕ → ℕ
  | [] => 0
  | c::cs => c+2^928*glue cs

def seedCells (w : Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,src,acc => (src,acc)
  | k+1,i,src,acc =>
    let p := (w <<< i)-1
    match findHint p with
    | some f => seedCells w k (i+1) src (if f==0 then p::acc else acc)
    | none => let (f,z) := word 12 src; seedCells w k (i+1) z (if f==0 then p::acc else acc)
def seedRows : Nat → Nat → Nat → List Nat → List Nat
  | 0,_,_,acc => acc
  | k+1,last,src,acc =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (n,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (z,more) := seedCells w n 1 src acc
    seedRows k w z more
def divisors (p : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j =>
    let v := 2*j*p-1
    let g := Nat.gcd v 2305567963945518424753102147331756070
    let f := if JumpBook.good v g && g<2^48 then g else (extraJump v).getD ((findHint v).getD 0)
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 30 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 : Nat := 0x1410b727990e01a7115f170287180f03fcf4e502cacaef2290e11f30bf0a0f0614cf0790110bbf13098f1903a728039f1f10c71005b70c04b71302a705b10b02ff150f3a063f0d01ff1123f724068712a11f471c099711029f02f01002af64dd8d2602a7180b8704c811a11527145f2507870c018f1c1f1601df160b8f1303c70ad008d915108716049f195f1606a70f0d8f2301af1e109f131f2bc18b1c1713058702a903aa2a0903e710018f1e09bf15472103c7150187177f13b6ef1c03ff0bc907e11601df30e2b71c02bf242702c10aee04f9020f0105e75118018f7104a90206d7089201f461caeb2901b704ed1f1705d20c141803c70801a711e29f1a02871801a7028355cbc52501cf0b2d4b1602df1001a71001b7044703cb01e419171c0f2201c764236f161b5f1c84ed24019f1c771c01ff270f3147262197952a2f1e572a0f762d1f021f275f251f2c0f380f
def q0 : List Nat := eval% seedRows 128 0 v0 []
def v1 : Nat := 0x903df115797103db70225ff1101ab870e03f701b10401af069804778f32ee1b2b8f14470713bf14049f0a07ef1103e71813af0b29e7080f091703178708ebbd180ad7020191e7090199f72225ef111f1214a70374a70413a7144742dafd110cb71206c70f9ba9018b1439f70904ef23e00cdfc5142f0501f722a2190de71227111f050c8f0705bf1019af062ebf0a63cf0032e71a0287043edf190faf2267170f87065ae71051c7071eaf0327021b9f1229870a02a70522970e19ef1541d71515df0c0bef0f1f1704e70f07871b27f70b7f07810344d74bf40918c722ab091b9f0f09df130f19bc831c01bf01de0f06bf1731c706198f1205ef001e8f0a08d70801b70349ff1e04a7101c870b0f1577310047bf0c0f0db9ad161cf7070f9f0a06f71e0f1e029f1204cf0f26e70d01af0801f70b09df1914a70b0ccf1c0ae70e0487028b170f1702ef110fa70706d7250904ef0f219f0c2fff1014c70a13a702bd121097127f09a10be2ed11029f651306f71603c71708ffef
def q1 : List Nat := eval% seedRows 128 0 v1 []
def v2 : Nat := 0x56b97080ea7060bdf01d60b7f0904c497050297080ddf00099701f6e41702dadf06e20c01af0f47a71001af0d7cb719d80a01f88f4dcc07018ad724064dcf150da70915b71502af0e27ff0d01e7f7103f0f01a1970a2f0e01f70824c71001a2a715328712169f16158f0647df0cce851301af0c44bf0a35b70801ff0543e70a0b87010384bf0401cc970f5f0e13c7080ac7190387131dc711472301c1ef06e9a0e7190f1721870807e70614b70396bf891f7f1203a08f39e49d18678f065f116f0c38d70249e70863f70279bf0d270b7f034ed7050bbf1312af1302b5ef10019f0d088f05b313860f11e704cab5e51a03908f0921c70104d7000acf1613a7101c871d0f970953870e5f052da7157712078f0407c70706e718f3070edf070ab7030290a704c902a8e910371128af0e4bdf0a7b87046d970217102ebf07088f0e0fd70c06ff12270e74cf0e50af0e028722a32240ef0e17af0bfe03bb0b0189970405df0a570189f61001a3b7131fa724271361df07038f0cb80a0fcf1f01d48f0b2f87081f0839f7bf
def q2 : List Nat := eval% seedRows 128 0 v2 []
def v3 : Nat := 0xb01a708271901ff1757870e028f1061ff1903ff1035e70d01af0802cbe7021f0801cf051f0501b7b71402ef070187067f0f54b70901f7067f25fe0b388f0d03c70408a5cf20a5e10e029f0a24c70403faa713019ff70108971503ff1005a9b7040186df08670701a3e70003ecf74e0701a1ff02928e2d004f0502df0196cb1703970d46ef0f54bf0c03fcc70201af0531c701e0a60804c70d4baf0712a705329f140280870b0f11bab90d019f08018ccf0d2ac70401af0601cf020191b7110ddf0678ff0b7f0e01af68ce0e02d708019f080187ff193f097721b7ef145f019b0b27050186ff1505948f0c0395cf1701808724f8a523028f019fddeb2002f70e0380b706cfd30901cf0913ff12e90615af033d971f770601ff0e08eca70bf908f107670602daef0377070f0501ff2d0301f0d70b01d7026b9716029f0c329f0839a70b038f870301ddd725c4c71601f70813d7071ff71402e8c70c63ef127f1502a71060cf0a75cf1a7f0b5fef094ca706449719d21b5f0a0f0d0f0501b70f2ce70b4faf067f0401a4970701bbb99f
def q3 : List Nat := eval% seedRows 128 0 v3 []
def v4 : Nat := 0x602c1df02570101d70717040aa0970804a1af1e02c60e05d70402abcf1a408f0203e70453a70801a1df1504efdf0202abb7110f0d770e01ff0d2f0560cf01c7ca0102de871602df01bfeb8d1502ef045ba706329f0735f7075c970404cf1202a1971e01d8af0f06cf07270801bef70001af9f0105f70502ef02029ff7061bb70e01f1f70a04c70501d0cf0d06e70290b6062bf70301eb970b06c0af1203e6bf000f0001ef04c806a8d91002df080185af1025ff0a4e9721028f0f01f712eccd2201ffff180485870e04f70f299f004eff03068f0b5f21fe0853b70903ff0a068f0c0b8d8701eb811602a7127f738cbd1d01e7e70b01b3b7126f1503a70601bdf70417f7050cef0505b6bf024f520d01af0c03e3a716007f07170805c70501d79f12ed971b689f0826ef0c49b70e03bcbf0501d5976fdded1501af08570b23f71ff805018dbf0202f2b7102ae7000edf36dd0c19e70d46ef0d04ee9f02370d62bf6db80f13af001be710018fef0b02a70201e7ff1601c2ef0c02d70e0190a70a371303a7080287020f010180f719a808188f0607df1f02ffffff
def q4 : List Nat := eval% seedRows 128 0 v4 []
def v5 : Nat := 0x3cafe53ce02018f0527040aa704a58a0d14cbd70002877a0503d7030cd29f150a8f0e01abf707508f0510a71001ebe73bf297150f0ae6870e271101870d02e71707ef0603fc871308858f0c01a78702689709439701a8e80201a702e20e30870a15f4af0507b701e1ab0001eb8f0d03d8970b7f0e02df971401a704470107d7000397038ddd0d38a70a6707fe04c4b60a46df010da3d704029f070baf0403aabf1604ef0404cf0a01cdaf0651a70c018cef0b1733f8f10d06f8f77201ac0001e70304df03efbc0202d8cf0102ef05018f0b02f705dcfa0d01a70802df0c01b71104a7020180e70346ef0d01ce871106bf1336b71c02df87127f28afe52106c1f70506a09f0e03da87110388a707029bef0d5f0508d70a02d70602c0bf0a2ca70207b71903bf0202e71601e71106f7047197103c870c49ff0901edc7097f0a0599a70102b704018f06370d03a70702ff02e8d515d787df1802d70105ef0e8efd0a74af050aff092aaf021f0503e70c53df23ee0d47a70503870a10ce8f033ff70001ab8f030999970b7f0414ff0b0ad1a70601c70c028dcf0301e7110590fbff
def q5 : List Nat := eval% seedRows 128 0 v5 []
def v6 : Nat := 0x1c0f02e4808f1204b70401ef0b2f03039f030297153f1611af01ee960b348f0c01d1f70601f0971109f71004870b03ff1001d0970c619709d2fc0002f703059f7d01f50206d700770105d5d7113701ffe3d51905bf24005f0401a70c01e70896047a97086cff0822ff0039970edc0001a70407c7076700249ef703029f057f0a03d70c02ef1101e1af0103d5ff0310c3df2fb00410808f1701af0f20a734da060ac70704ba871207df0602ef0501af0499ce0c3f0408bf110f0c06f705829e0e0202e7054f060fb0870101b70403976d0001f70104f9a7095ef707f19c05039f042f0404f0970806bf0a7f06028aa70716c7709a0701cccf0b0bb728bbf70d09daaf2a6e04d2db117f060fc70002ffd70001c9c7018c0a05df05afec0502970b05f71103f70201df0601c2bf58be0d03bf0a0cc70061e70101b6af0507f70904bbcf1703b48f10099f0d02e71fe2d10e029f10770204b1870a0bef0b019fdf047f04570b02c70301bf030587016708dff11103a9cf125f0507e70203870008dbe8cf
def q6 : List Nat := eval% seedRows 128 0 v6 []
def v7 : Nat := 0x1a4fc0401c5c70311ff0002f8cf27a9f50c1bd708eba61006e89f1212af0d2744efcd0e05a70b05ff05ffee02e29d52f7d11303870505870f13e70502bed70102ef0507a70408dcc71201af0e34c702a60e08c78706c0ee0c0b9f0d0e970706d70406f5bf22dc0201a687098602f5160f870801abff0a078dcf0a42e4ff1302bfef0301af01bee60a17ff0b03aea722e31c0aff0c13ff031881bf0a0adf0301c70f09e7057f0301ab8707069de71207e70303870307ff04c40a2ccdaf78051adf0ec1d60a05bdff0e03bf0012bf0701c70105faff0190850107ff040aa3870bae9d051f0301a70001b70003c70a02af017f06f8b508968408048705088f0a08bf06dead059819172101cf0606ef08029bbf0d3faf0203ff870e01df1707ff24fdb7130de7cf11d10008bf06b8c30306870a0295970204b3e70fdc0bb7bb0e01af0c01f70e01ef09038f0d0ee706038bd71601cf0414ff7286090ba708028c9f040f0306b5c71c0d83970001f701d60204ef0e07aaaf0a12bcb71002d70a13f70604b8e70c0ae702088f04ecf61387930e23f7033cc706188f090c808d8f
def q7 : List Nat := eval% seedRows 128 0 v7 []
def v8 : Nat := 0xd0cff0802c99f06aced0a01cde702aaab0302d7070897076f0b01ffff0a0ae2af079b93121a8caf0204f709d5039e081397080c92f70a7f1002a70d4da70301db870319df03019aaf0817a0cf0f01af080caaff0f01970a0998df0a1e9f0701e7020b8caf48d205d41708e70802e7041f075f030f080387089c5982d9110f11048bd70301ccf70806b2ff088fef0604870f03a0a70c05ef070ce70b14d5c70302f70595060a8703840277030d871d0bb9f4020ba7090bf703e501b79038a309b8ee0b7f0937cc8f0afb830a270902870422a702a60290c50104f6f703dac60102ef0b16ddf71a0aa19705f80957cf0320acb705019ed70a11b69f0001970303e70b0f080c971102af0dd909fdc40004d70117250506ef0c28de970405c70a01d4a70fc8f40703e703088f0491050ce709de060898bf000196ff0d07d70713af0b01bce706ab0221870712a7030194df065ea70205d18710670c05970b02ef1513c5d703f40302d70609a4970503929f00139f0688ec0c07e7030ae9ff0f02a7100397140ae70b13ff1012b1d7ef
def q8 : List Nat := eval% seedRows 128 0 v8 []
def v9 : Nat := 0x122ef0317af08ebc60308f08f0522af0501d5b7080f94ef28ad010d8087017705270116f70316bf05118bc70e0204df02ce10069f0611a9e70c3485df0f1eadaf06c902ed13aa0b10a5e72299a81221cf0c08bfbf0806ddef0151af05e191b511019f33fcf51602d70a2bdf042730809c359c9b1003ff0511c70214970015af02029ab702c1987e3502c5935d860301ffff01f7e601038bb741d9db197f0f0eb70317060fc71507bf03f50704cf2e1e0403bf2cc20d01bedf010da587114a8dff0301e70003b6ef03ebfc07aad20b18e71202a3ff0c0c9da7100b858f0b039f0504ef1e0414e709de09d502ea010e87df0804e70207c703f4085f03228f0d091292a70518f8970402ef09f6080bbf020df4cf039800118f108fb1030f0306b70501a7027f09170357020edf010bd703ba0301d702029f0b8afb0602b3b7089317d40496d20802a7040291e706ff841009870b0f101bdadf047f02038f02eb01f10502df0004ef13a4010f0d80850d08ea9f0504b7df0b018f1aa7f5ce
def q9 : List Nat := eval% seedRows 128 0 v9 []
def v10 : Nat := 0x301e70a9f890c2bc70767031e9f0301df000492af0a59cf0535df06cee1096fdfaf15b1e30004970403f6970597ce0308f4d703fabd0001df0110cf062de49f0bc9a99d1a14d8f73ae81240c1af1128af0914c1b70c22df1b07af02670b10ecd70f09d704188f0b370e19970202af1489b50001cf058e0517ef0a3daeb7128610bcf303a7b50001f702068f03cca51ef7cd03fe05d302b2038e0111b70401970218b700039f07b608e40112f1a70008df1a531319ff0503878f083f870001c08778850a039f020382a70703cabf0906a0970e02871101ff040e9f0805e70f2bcf0205979f0121c6d70ac301cb0cf112bdf904038f09148f10b5b30d7f0925ef0205eb9f1aa40002cdef09c9c60103ff0208d715d99e040bc70e14d71118b700028b9f03d8c10385cd051f0702ff8f0301af0110cf0905eef71110870802a70501e70b07f70623e70117f70211d6a7160dd0b70f27121f0a23bf0c01af0d170b9e890b0ac7080bef11c4b60903cf0702970c1dd70a0bff090f020bef04edc40502f708e30523d196df
def q10 : List Nat := eval% seedRows 128 0 v10 []
def v11 : Nat := 0x80bef0a07c70815fcef0150ef031ca5970209d702a607d50207e708be013bcf5694fb002700198f6cca9b1009b7011be8972c0114d702ad0101d720bc980c06e70109b70a20a7033bef0b1ad4871223b701a401f30402a70a22a7022ba70aafe2052dcf01e1fe0decc40d04a70409b70a08b70b37c6ff08be0315e71a95c40003ff033ff7060483cf04a3c30103ece708b09c05b7ea06e50136ef2ddffa06170a5710e4d30913a7090caf0d01a70c2be705039709eea1040cb9af0903e8a70b19df1aea0708bcdf1516d7030397010ea70202b700049fcf0515a2f70f0fe716349e8f0512ef093a970cbcc2020cc2ff1002d0e70232f08f14189bff1412bab709048f01019703428f080f0403bf02109ba702acd301dbe302a4ed0150d7131dff28b6b71316ef081f0607af0d02c7050cdf1209ffa70801909f0d3087020c92871345bf0806ee9f041d8f041bb70003839f13fbd411f796020c8f09148704c3011da70102ef010edf16ca9a0d6713570a03970b11a77d360001cf01fe078a07fc0ff20ae80e2ebef4bf
def q11 : List Nat := eval% seedRows 128 0 v11 []
def v12 : Nat := 0xa06e7055a970c88b3058aeb0789ea0cb4e57b85062acfcf10abdb0c03ff0116870926c709170d1fb701028f00329f020b8da70202a721d00105dcf70901a28739850804cbdf010c9def020797020ebf0608c714b9b5090f0d03af038e0d8ecf932b83f51723f8df121bbc8f11670f7f0a0f0a06a71040d7081f0c029f0326e702238c9f010e9f035f870c8609dbee04fc11ba0426a70104cf0a1af72fbc03129edf0004b5e70bcfb40a44bf033db9ef0705c70340df01fa14b50710bf12cb0121e8a70107ef01fe0277021c9f0157ff080189cdff0e370428af0810af0d29ef0526d70a20b89f1bd8a6329b0120e0ff08bb4499d4160ca71630a70b21cf0803fecf0b9fb10e1081871b1f870b6708d9df105f9703ac071f80e71a40fca70b670604bf092ad708170507f706c1e3f71725c70720bf0409c3970580f505068f178209019cff0240c70103adcf0011ef0723f709e1a11001971301f7121ccf0902b7041e870f1c971003a720841003e712168703c2f61ae3950d0193dbf707f80609d70045970212bfff030a8fe70a7f0a3adef9cf
def q12 : List Nat := eval% seedRows 128 0 v12 []
def v13 : Nat := 0x97fc70901d0970009a6af0a10d9af0a03ff0d0dd3ef0c35a708399f010585cf1cde2993b97c27b30751b70222ebaf0617070bef45030bd70501ef0126cf13bc0128ff338e020aff01fc2d83930e7f0d02970e01bf0d01b70a2b9702370026e70307e70621ff0509df0e04ff0bc4010eb0870206d98702ee003d970202bf015fd7051caf08e1dd030dfc87130aff046597010a870701ddbadf05a62be59a3500570101ff0204ff31850214af0d07b2ff0c98b601a8ed07f1a606ea9807f4830214875afcbe1858df1028a5f723f6021fff01bcb6127f72bef9120180ffa701c9ace91003e71278ff0628d8870c01970a3ddf09fe910816af021f0424e721b3a00146c707170824d70228a3cf2a0206cf0407f7080ca7001f077af4df0b8d0c9c17ec0727c8df03e50806a4873ef99b0136f70733b7218ebc04d5db081ed70404870207f70ff20608c70002bf0703971006b0970601bfbf0807cf9f2cd60b09d487060cc3b70d20f70d2f104e97bf16f20ee002dd0019ff0046ef24ab9c074aeaffef
def q13 : List Nat := eval% seedRows 128 0 v13 []
def v14 : Nat := 0x207b1d71497c30a01f70942cf0a3a99ff0a32ef082bedbf0d01af0c670a5aef079f9f0b4def31a08e0007a9970a01870606870605ef0ad6031fff11a51bc400679f48bacc0501af0a44bf0b1d8f0201879f0037898f2af0bc099e0dd52ecb0202ef199b6fb636c2a30308df41a3f201ae260219ef069e02c6083df70149972dc0358ea409199f143abf004c8f0166ef16feda025fd7057dd709dcdd0912a88f05228f080f086eeaff0204e718ea05ae03470002af03f216f6004ddf45fe33b0f0035dff0d18d9b744bd0109b2a77c0111e2d7015cb2bf0a3cc70649f743d007039f08fd8e0511e7059e950001abcf08b9c50130b70d0284d70407b3a710a88a091f0603870510d7070cbf020f0716b701c6fde11373ff0631e5ef132c8f1268adc7037f0b46bf0106bf091094e70ab2a316d0f31260cf0531ada7013ad18f00559dff070f071fff08428f02d91ca40616ef031f001f21c38605b4ec07c3e35698068e033f0503cf0007f7020ef735a60dcfeb100f80870f5fdfffff
def q14 : List Nat := eval% seedRows 128 0 v14 []
def v15 : Nat := 0x6170506d70308b70f01d1f7017d97cf07370906d7020188bf080f0302e70702b7074997090387080ec7004692bf07028f030f0b01d0af0113cfd70227d710058f034f16c6041caf19960301e703579f168ce6002f81ff073ff7018dbc024ff7027bff0744b78f0334adcf0302a709dde10e01f70803af00068f0479bf45ee0202ef07e401249f0738bdf703820b95c109c805850103b703c6019ec40757cf08ff8b053ab9a70f01cfd0bf0a71a70853d70841c0ef0626bf0060e736b3f3188c0241de9f058c31a43e0188a7de37988f16019f0ac3e5115f0e0183870f3b870b18af080193d712d4aa0a0ac7e70e02f8a7071f0507ffcf0712fdd700028ad71a37ef56f99b0e3f0b6f0d7edf142ad70514870243af013dc687117b87130181818f0c68870710ff2b810128af27e10013dddf0bb3a9036bff0303870201fcff04c405a1aa61c20190ec47d005068287060cabaf127f2ed5d5100197193baf0301e7072f0101bf013a970f2c9f3cea891107ff090e8702a30201bad7073b848f0e03ff14778f0802a7cfef38a1020188f7010b98d77699b6e8
def q15 : List Nat := eval% seedRows 128 0 v15 []
def v16 : Nat := 0x720ba8f020f0a03bbaabf01810057d6870005af02ed29f40267870c50bf28b1ab72d50fd68e1dbcfb3e02dd0020af16c50101d4b701b493ed1001a8876ec9e31201af1701fed70a53fedf0954b70c15f1df01f69ba90101f7df0a46a3f70043d8bf0230ef097aa74baa010bb73891b81883d3040eaf041acf0019970501f5eff70bec048226bd01218f002bc748d4004e999f037f051fff03f63c800128af0a60cf000b83df014289873bbcb901370501f70139e70019ff060ee71d800004d701ae00609f041709b5228821db4af4c60c43f702fa0004f70601cf06be24a9079211e10550bf0cf195050dafaf0f11849f000395cf095fd701d8cb000dd9e7080a8f074fdf051980af05170a0fe702209f0218df0916cf0903f70a18b2e70183f0c333880038bf0649ee8f0501a70604cf047f0808e718a5860961bf0bbbe3000d9726cfd50937cf09bb8108569ca70509e70218c70c0bd7058e9ec71050ff0e01a70917ccd70bf98c01039cbf0509a2f70317f8df1202a71052d70104a701ad011e9f0603ff070cff060191fdecff
def q16 : List Nat := eval% seedRows 128 0 v16 []
def v17 : Nat := 0x2308742a2cb0a31b70501b3df22fd0212f48f01a1a006aab616aee10901cf010494bf081dc8e711dae819039f1401cb8f1309b7123a870501ee970002b49dcf0201cf0501970325d753a80dbc1d9a06ae040cef0670d761b8fc0e09b70f5a9718a00f01afaf0001ecd7060ba9870418e7548aaa0003ff075a87081d8f0e73b1870c0296a70701a9df055ebeaf0401a8b710778f47d5ab0d02b70e06df0724e7070190df0d05618f0603d7000ae702529dc706f48d01b38802038dbf114db70fd60702a70505af109e0227df16c6066087043eef1daba20a7f0e0aff0b0db3b7025fd701718f2afeaf072fa7021285df001ebb8f170bf70f01f29767bfdd0b1fe70603ff061bb2cf0a01d0df09b1950603b7af4faaa301f680778e44dbfa005f0001cf0da902088716ad79ce0a079f0469af0b8402f94ebc04f84dc8d10cbdc20b02f70503b70d02f702a4c70d02e70755df01a674058204e6239032940836a7091e97060f0503e70305ff1792060196970df1fc020dc0ff038a84010ac18f0178ff0002fdcf43aa01b99df4a8
def q17 : List Nat := eval% seedRows 128 0 v17 []
def v18 : Nat := 0x703bf017f0a04f7021a9754a9087f0a2be70214df43c303f58d01018487070889970603f6df0968949f1813f70b02d1af0304cdf7df26c60002bb974aad3794ae05b8f1000ed7e726c9b41005a7140189ef1058f710c58d046395ff0b11ef0e58b1a7070f8f77fc00309f0a27ef02fc06b96aa301108f5faca331a502c6ec0408fa870105e6870c09d702b60742870019a70586067f080290cf2084a50028af70e0c805be820b81ec61a8c843c21d8d0054fcbf0108bf020ad709d40388dd6cfeea08f856f60fae0181ecdb0bee11c8001bb70a0f9f0205f70009a76aa503b2c30202b762ad16850174f7079504cb57f7da128de60a01b2e70119c71a720005b703d8099a01018dbf0074df20dca9070bdf050ff2af080196cf0a26bf1384e20e24c2a70609d70e0e970325c70d20ef0101c1b70501dc94c70445ef5901728f0dd901def966e4d30d06ef0338970a01de9f44bc308fb50188f112e4930203b1e71ffccc15847c03f40301e5df01b6f7bd10069f0901cfcded9f
def q18 : List Nat := eval% seedRows 128 0 v18 []
def v19 : Nat := 0x204c70a52cf0a2fff0a63fdd728caa00108d70530a7004fa70e019def0003f707fd0196ee278cb041f616b501019fe7789533bb7501ac050187af06a616b1912debd902d1ae02329f13adb804a8eb2b9ad80a78fa2dda01c6b849ca0a02a4df0101c70001f5d7070dd7ef04779baf0c5dff0779970602a3ff0566ae8f0602ef0406b70804af07049712c60501fbc755a3012dd700169f1b952c90050c870527ff6ecec403b2c201158dff0413ef0d83278d1031c70201d8cf021ca7006e970a28df0001808f0210f9b774f5f609670d7eb70528af0b01ee97039deb800401859fcf02019b8f6cb6f00eec38b40195fa01d4016e90c714b98005019f3c800290f5aa0adddd95133d871601cd8f0e4ba70328a887071787df080480871678b7047fc70dff9b090280cf7db50622edaf04a4de1482851e70a70a02ef0b770d0480877b80861c0285ff0e73970a028183ef080ba70e32f7090199cf08019eb7022789bf02c6de00018fd710b1b304f5fd0171ef007f05fa86020c85bf0dbd990205f701fade0716dab70f74df01fd0901f7fe829f
def q19 : List Nat := eval% seedRows 128 0 v19 []
def v20 : Nat := 0x2e5fd91046497108edd01ae00019197df0b0189ac87040fc74bc3080f0a03a5e701a081d31cc5015fa72d8d021f5e0403ebceff029d0010970285c901f80601d59779a004019af3e7012e870010c77d0101d4cf0702c8970913e59701868c9328ae0075eeaf0c8e061de70316df0201af0ed001b1c802e886040f039506b90184fec1000ab9a704d2ad0601c5c70a1cef13a8b7077acf09ce0257b70299279819e607f3f90e0190f70136df072ee70627870c1bb7af04a19e0b9a830503fdc70001b3cf000bbdbf2afbed0709caa701bc8e0ebd09fe10961bb4ad29f3b70933a3970708df0a33d70850cf0d0288df062abdef62bd01879a00028aaae7018896001dcf5e8d13a90193c0801007d70c15bf01028ca7678060ca1d8c32c0a012d6bb1ac3ab01b38d0203ade7042d8ebf0188ac097f0402e0d7003dff01a9ff8108370b56ff0e08df0601c6a701c4982eab9917fe960005d8a70702a70201fed7129fe60001b38f2cc79611018f9707bc00169f05b6005acf0712e70901e8e70114ff1201adc706018ed0a7046bdebf0b04b70a02b706029ffff29f
def q20 : List Nat := eval% seedRows 128 0 v20 []
def v21 : Nat := 0x3cf61f1e90a028f095bbf0302adcf0476a7093ae70023af25d5019ba2fb0605f28f02038aff14c4aa0249e701cf980c12d70d01a7bf0c01af0302bf2fcd012fd768ed11748711eeb511408f106cbf13b90101e7c704039713b407fa7a813acb880701b3cf060bc2c7010dff870602bdef0540df001f87bf090389ff053cf48f20e3a90d13ff0c02f1870d01f68f0038d2a70013db8701a5e4de24e9d50951b701a6de03c1bc0189c1da061dcf36b501e48e01afee04844db10001a2ef01b2cdbd01d0b506770601ff0803af36cf95100f100184a732f2010f0405a72306e20302df2eed09fce90f1c9f17e941f3050dcf07778717ed60dd399885138e0417f7ff55960702b2ff0808e287001a90f704999e0139d587000bef0d338f0401bf8f04738f0f960c43ef298d038377880006f4ebd704901c0516af019bf6039ad301aadc950de604029f0003bf01c7dc07098f01548f0802a0e7228daa2fbda1001f9ddf3ae7dc071dff7ac1109adf047db70002ed9daf0f06e70c05a19700019cb6ef1d8c6aa60306970716ef40b609dfdc039799097f02d5a0808e
def q21 : List Nat := eval% seedRows 128 0 v21 []
def v22 : Nat := 0x1b1ba0a01def18f0008d71af40196ea0401a6df0282cec005bd5e05170312df1da059de0201f2ef06018f02de06028bc70001aabf31a801b6dff901199ea70493d20906e71781bd09119f0bc8b50d02d1ff020bef000fa70b57189e2cdd097fe70803f5f740c29505229c870502fca70523e9c7070c870903a3df45fca8074f8f3fd7a90b41d716e3db0801c0a7080382bf03b6e9cc0377ff048a10f243c454fd4dc9038a18a901d199a90102e0bf03f60a0283d71bc648ade5011890ef0dd90291e34493c528d1a634aa013f870567df014fb702efbefe070c8707508f2ba1fb0f7f0661c708019cdf01cb8349ec28ab6afaf50101fddf17e58d0901fadf41d1ed13039f0f01c4c7055f040fa70333b7047fb70eb24fd5a51601fce70f01de87199fe10c01b0ff8f05039fa09f350c06ef0521c73a92389b5efa61820101faf703930440d768953de4d921f5d104a5ae1cfe1c94ea02dce14088ba01a1820406e58701f4de1be7ad0a13a7ef06dd82138bae01018ef3ff1001b487043b8f0e039b870401e3a6870a01c49ccf01a8e60b01abff0701ecbf01a9dd0003859bf19f
def q22 : List Nat := eval% seedRows 128 0 v22 []
def v23 : Nat := 0x40387031c8f0001d8ff0302c7971b0102f8e70905bf040291809f160586f70406b9a7e7067f06039b8736830285f6c50397ea019ac40501d8eacf01fb08b852e861bb0201feb704b6f501e285e01ed2f307f8088860f843c002f90cf504a1a6881199ed0f02df0503f7ff0d0f0d03ff0712ef0c0197f70407a9970573a4bf0a07e70703fa8703188f01e7f5060c80e7001ff9b70705f75084a2090faf0b0ac70b37af0003a8d70401ac87519003589f0101f7b6d71703f48f1b048481b70010971202c7f756dd0502bdef077f46c7ef07028187012795cf24ccad28be910108af05d2ea05e68d0202acff6ea2890d01e48f0001d70af9b50401f7016bc7060ef4df0e0eb7a70207d0c70501f7df01ceb0db68efbb0f09a1cea728a9019bf364b50714cf03048c8747ccbb28b1ab799384097f041f81b70817bf0901c6a2af0003ff0001d9af0444bf08778f0c01adf8970c05a71002f70b07ff03028f8f0801a3cf01f1ab0ece0b9801c4dda3021da89f36032fa760cc4a8843dd060bd702679f039ce64594a901e7d3911683d101c2d19001cac60001a9ebef0392550dde02ed0003c181d7af
def q23 : List Nat := eval% seedRows 128 0 v23 []
def v24 : Nat := 0x1ff5c3111bd71307d5e7035583e760c90496829a0004df0203b735e001d1d001e3ae12fb02f8109416c502a6f9c1060f091c9723cead0d16cf0bbe0eab0302a6ef09039bf772895b8fdc02bcc118e401f08806dde522869d02f3a222ac0198dfb807f90157f717a5019ef4579b27de02d9eba5080f08649f0818e70702d8af0805b70e02e897005df747a0025df6df0002e78f2baea80502a6a701dbdd0307b6d7040fff0a28b2e7025e878704cc12a427b821cd0048cf0358bf0027e722b7a50701d5970a488f0d03fff70c0299b3f710ae8b0c01e0a70b04c3b70221e70501d5a4970b01b70c04b9f70413c70403870302a58709469701bffaee4f8d0357f08f060fef0413ef053dcf040598ef41b6031df72b0bc61fe14e8b907d0045e710d53add15ce12be019fac0193c001088704ea8e04f8010192b38724a9b95bf8e07fc2b30e03cce70103f39f0189ad0001dbf719d4901cda0501f88bff0a01f1af0701d1a3f70508d7020a970708d70308a7031aaf0a850303f8b70607e701a2e3065ab71b020ba752a2759104adefcfee
def q24 : List Nat := eval% seedRows 128 0 v24 []
def v25 : Nat := 0x31c703f0ef0d01c1d700659f020b9f01fc0ed001a3e201a7c8760301ff0918a70201f1ff2fd60631c707470136fa8f0306a7d736a5d8076c9707c98d22d1e44c9103a8db020b88cf0001bdfbc701f0f7f30d3bd7021ed70005828f0301888f01cb9d7c810de9decd0990ac09dc02d5beac0a02ff080fe70301b8b70401e58f05028ad703d5f80444bf0197eca20affcc003ebaf703ade001b38d31eebb3eece413f938cc0cf201d7de15e506beb405d0e99e0e02c7bcd701a802b48608728f01aeb504dbc30ee5e00002bfc1ff09d505c0de91060496b7768fd50f26c2df0502a7cdaf040c8700028daaef06e7bd0322df48cd52bd0002c09af71cf02ab370c6062f01438f46d58b0a1ed73c04bebd05db07d2dafb0901baf701fd02f6f87e08029bf706ee02848fa032f0cd028cc10461df0708aaf70416f702b4adde0307a48f0001e4b0df0112cf0734a77dca03228f0605af9f29ca0201829757c534e402a5baee05ee890193c5911209cf0c36bf23d7e50c02abd701ff92031c970b01ae8706a364ad0cf7a50504dfef38fcfc2286f80430a0a70403e70502fbaf0138c4a704e6dab2b9
def q25 : List Nat := eval% seedRows 128 0 v25 []
def v26 : Nat := 0x3f6db0042e6970d04819f0ca3eb04039f062cdb8f0319df0013a5870033a4a74a9ca10281c90d06bf0402a70317c70310970153bf0603bf20a258920184a6031ed7075aaf0201aed7020589af0338fcef0802d8b0af0b05b0c7040198ef0406bbacb7005d8f0203918f01c2c60181ddbb0fa053d5d301b7cf9351b201fbf5199c06d484079beb0a2a8adf0683cd06d1e1002d808734d79b09029a95ff0a03870076970503cdacff0801d58713b7aa8742a5f71503b0871702e0df0703f3af080994ef02f5f39a0b02d6cf0c03db9702eaa409029be0970604870301b7870704dcbf040ae70601dbdf01068f01ffab01f4d802e1cbbe0b98cd04928c02e6bb31c014228f09a0b95dfceb0f01d70c02ceaf016f430207ff0602d70514b742fc1f953c9800019aef04099ed77194800123ff0305ce970a23f7071a8dff0315cdbf069be504bf8d0701e7870705fd877ecd013b96af03bcfd0505f08f7a868e1103f70f0691ef0a01dea7037b9768c9f60101af0027b738be060196ff0102faaa8701e5c102549f0622f701d4d102ad920297bed802c50021e7061ca701ffc50701c5af0184a402e49b76f936a402eaf6c0047f0d0697102f6a929f090b9f0a05e7ffb7ff
def q26 : List Nat := eval% seedRows 128 0 v26 []
def v27 : Nat := 0x48cdc0503cb828f060393af0601a6c70b0399df769302d9b2c123c4eb0c09d7061ac7013bff059ffd0501bbff06029ba70197a90b13a5129624ce0401e6b775840802fbc3ef080b9e8705cca134fe8c0909d71a8b060d8f020191df3fc43689007887250604a79f01f2f403c4907efb850302b79f03c1ffac0005ffa7034f92a70305c8efc7028c038e0e0bff0afc0246ef03c0a7f019e00c8a02e0d112c202ee0487d8d40c00019702829602de1a8c005f0a03e5d70a09870707b59702e086e548bdf40a06ef0a04cf001bc70b02a3f70383e978901e980004ef1ffd0301d99f059cc4c91128d70403d7af050488c70bfc0187e9b4051dd8cf2dcd3bf2c71827e99f4fc2940188d8f20b20a7086ddf0404e39f02a1e202a6029fba0306f0aaaf1cb35d0303f70480ab03e3d3039ea8b00002971bb50404acd77fe61e80034a86a73dcadd45e613f6bc29d5c804a3c40181dca206cebd50ed8b080297870201ff0302ebb70302ffe70703ec8f0205d7aaa72692ef09378728dd1df1cf07519f056eef02028f0201c3cf04370505d7d701a2ac074bacb70206bd8ba7af
def q27 : List Nat := eval% seedRows 128 0 v27 []
def v28 : Nat := 0x52ddf77894fb408ef8b05c9a804a3f1e00603a6afa7031f040c9f08059702d305e809f2040f041f5e93c70c47056c870104f2af0202e1d70328df02c3940206a701b4800503a5a70403bafcff0862d3af0cab17900225a7328d01958516e197e71ac29b141b870d0585870e01a3a70280810401af0470e705acde02049ee3af040ce1df0cec8aab0401f70926bf0560e70695b5030491a6df060697ef02a1d828a903b1c7d10da506e5890006bf0184ad03b7bb965192d002f58839fd1aad02f89301ade108bea6a30d09b70e07f7f70502df0714a7060db70c01d2a7085dc70693a10201a6cf0902870b13c70401a1a70501aac59f47f8d30717c70507f3ff0907f9f70701dfa9e714d5b40e1b870b208f1301c1f70709fdff01a08b0bfc03f6d8840b0887fc97047f0502cf04088df70201d6af03fffa01d8d101f9809d06ffc6548811af913096a8019ea6cd0d21871503d0af0003c70216a70ecd0251b7030bd5870837bdff0815ebf587034acf0039e701dfce01f9a205d9be0001af01fdd0035aa8d70182baf903d09a1994a10e7f07719701f0fc0a87c347b7a0079d860191dcd904ca07abe487c9
def q28 : List Nat := eval% seedRows 128 0 v28 []
def v29 : Nat := 0x181ace4039e012cd735f19b0101c3e4ff6ec6fe0601c4af0502f3ef0801b5e70b03cfcf039c84038ddb0107f703778f308c09d687f22869048c04049c9f1501019f03c8fc019ba305de8803a09104c4d3a00501ef0124ef0403d69f0373d746e92de20a53870501a4ef7c0806a3977b02d5bb01a9c50293a0ad6fd0ea0db68e0401b4adef038313fd0d278f0503f4ff01b19a03c0b80690ca05a9f284010f0802a4970a33e70b2897090587f7080c87060297ff0003bc870602f9bf0401bed701b1f9ae027f04bca103d2e45ca2e5040992ef0dd3be06fd021ff70dc6bb126ed70359e2a701aea1ab2cdcd90d048ac7068c6ec306019fb7030196af184c870101af0302df07b3ff090483ef0403ec9701d6a902f103fd8c04b1e9ea0c04808f4fabbb0c0dca970503a6c1ef0b06970b470837f70408d9cf4595ab38e6a10c0cbf0502cfcf0601c09f0302febddf01b38881030185ff073bef0208afdf0023af05b7bd0602d9af0003ff01bc8159e90403a4d70198fe8e51d401ed9325e60403f9af6dc40218cf0605af9f01a9d906b860d7a801bdee98074ef6af02f78b01b38a01b5ed920503f0870245e708ebb68788
def q29 : List Nat := eval% seedRows 128 0 v29 []
def v30 : Nat := 0x1d9dc05afb9801d0940a0bcc8f569ce808d88a0301beaf07d5b0131c99b77e87fc47d0830bf28e03018ccbff2fd5020bb70408cf0a07b4bf0009abcf1bdb84b83ddc0ca8a605ab9e95079648f514a4198fa504028e9f0603c9ff249602c6dd0b0cf70423f70d7d8f72fa01df908206dde035e0a001aec3f901eaea9b0bec01df8b0336e7778d0101ff8f01cdac0102e59f0610bbadc7049fb405a9b1d404ddb30afc92950728af040a8a870d068daf0445b88f010a8fd704ba8dab0403870401a6df0209b6b7049adfa514a333ca04fa0808c28f0704cfe70505d48f04fcc78e0001d1bf0191f422a2007de7004701c4b50302c70605d704ace30803ff0a07ff030faabadf02b7b403f9ac01fca20605f6df149b52c3048ff2a35fd29920e501bd84030488ff1ca502a5a80b58970405adaf029b9c5feca00487e699028eb30fff9503c8caf23295fb0601af03defc0702ef04dadd649d019b8306d88904c09be818cfb30a0cdf0e06c70a03970706bf0803c2d7018af1022fef0011cf0ed303d99a40b40409d70a2d8f01d8ab0c03a70601c68703fffe092c97060c870209d3dfe7ff
def q30 : List Nat := eval% seedRows 128 0 v30 []
def v31 : Nat := 0x301f711c6729906dede0301cf26e301c5ed019ac31284019dc306bcb8280285f7980486aed1069ea50cb68a0d8ae50269958f0805a5c3ef0101f9870501eeaf047f0b079ae8f7059dfd3e84e704d3fb0b0ca1b7030490e706cdd60705f4dfa7002d87060485af1005a3ff0f059ae702adde019c8204bbe7e8030fff040ae7088e010787020be1870bea0338bf30bcdb08048f0903c3cf01a201b6cd0230bf0014d7030196ff69b60498ca9054a8ca27f50318c8cf0b87c340c0f60301d18f0112b29706e281103a871102db870202c5870b11bf01950d0029b70604cf1fc41ffd022ad704e1b602b0fbc92e9def0b05a4a7024fd730e901fe8901d2b80301eaa2df060be48f0823ff043ffeff14b4eb2d97bb7e92eb0701f491f70b07ff090bd0ef060bb70b37cf0e04870801b8c70303faa70701d193e70351b708bcdc01a5fe0406ce9f08a0fe19f105dfd98b050cec8704af80824225960001a0ef08c5d46bf304d4f401e79e0011c77301f96acd04f2c98c5ceea606c48b0a2dd70503edbf01c9a00cc41ca002d90297890389aa0e8cf70404eedf2ef20938cf063bc701cbe40bcfd980bd
def q31 : List Nat := eval% seedRows 128 0 v31 []
def v32 : Nat := 0x5880e80581be8001e8c105a7e2d6041f0309c7032dff021cff0505db970102aaa703ebda08be9405aab006e7dfba17e802cdb203b8c80703ff20920285ca0890e5c91d97db03479f0401af01e3030885df03370302f710910608b8b703efb304dffae401f3cfd805198703d4de1001aa8f05c1f602fc8304cb22a516ed05038fef02eb71830542df0101d89f0303ffef0792ad020193ff06029ee5af42e1e9328a8d0003bfb6af0260ef0268bf0803d7c70605ff0605f1ff0c0ff70901c6bf49dd03f5f401bcb60065a702a482030ddcdcd7029b5001850103f2f753c201fae3000599c720e43ff10d8fab06b8dcd202029dd70207d7af020abddf0292d2b304a7f29844bb0183e337c101eb910283d606028ba70303c8df0bbec3b40101a887050180a70405dfe70201af0a42d70c03d8f704aea10310af01a401f40a0195bf02e7a501fdae960401f7019ac6b811ce8a0201d3c70159f4ef0f158bff028796a60d05cf970502d70353b70753af01ee930301e69f018de301b401f5ed010f1797bd050ed19f638cc8070da1bf05b2bdf50d0aea870631df0403fff7050cf2cbbf7c0cc8fcbe8c
def q32 : List Nat := eval% seedRows 128 0 v32 []
def v33 : Nat := 0x479f93090deaff0abbde0addbc0f81f3950e8a83010890eec703dcb026d005969427c9118681ab080383a70d0ca1a70c01e6bf090a87ff1003f4889f10e0b4020f8fcf070bfb9703a2cfd8029d08b19c19f2881a07cfe71506870501af0c1792df0015f703f207e0ff9d0c0f84f70d1090ba870220a7041af701858c0601af0401f5b70807af0209c08f0309f0ff0207cf090193b70202eb9f02989303d2b1dd20978b68fd0106eeef07e3f90408d1970fcecb26c0fb106ab6c701fada1e8b9960d3f601c580a30b07c08f7b17a4001def74d50202c1c7048b960901e8df0d03d2cf03fd06018ae70001cef700248707ebfc1d9990ab147bff025fa3870ffbfb06d0e09004b89d052587c1ef04eecc03e4de0fc0fd44d301b49feb03b5c6fb02a59bf30530e70b1e870508a9e70804dce704319f3bac07a9dc037bfcaf050ed5bf020691dc9f072cd7040ce0e705b0c1a3091cdf0516cf0d20d7086c97010d80a73ad20319e70205d38f0576d703feab02cafd0782d8d60202e744a3020bf70501e4f701cfd802b3a82aec07c2fc0884c601bec1028195c903e5b01cd901e8d80781d68444b91d8c0bdada21b3e67cf38479db0e9aa9c29c
def q33 : List Nat := eval% seedRows 128 0 v33 []
def v34 : Nat := 0x7fb910309df090cd6bf09ad9b06a1830acdc588021de704c6095ccf04bb840744870a0a908701a9e5fd0e04ff0a3715fec10814d7040289ff0505fe9f01d0eb0a89960447c702fd98ca0ac3e901a4e08c0784bb01088f031ca8b708119fef024b8701a1d1f30002efb9d703fddbc52ca5db0f08dd9f5e9501b6e408f366da0502a3cf0402d70d02e5c70204b7af03b8bc13fc0108f887110ad8970608e588970b068087090c8708b6b68d0f0c81df0206dc97bf0a04ff669e0504f76bf30a0fff870320874c95010193ef08ec808b07188f080bd7051295df021fe7010590f70409f702f1b102b9ddd17a8c01a9a80480da09a8c9007f03f405a98b02e3c00c93e802d89ae001aa08d6e81d93c805ca90900844bf0207dd9702a2a003bfcb010287c70101ff0466df25980d39e706b9eb0ce4ba0311b6af02a408b5c6c601a6dd06d29fa50517a7031d8f01fb0612b7047f21cd0be9a7041fc76db20127970da1f9070fa9d702d105e80643ef04fa06c58b01b4960201bf0201b1df05c4a106f5cec10113ada70ef2e10001a3c78f032a970501b2f702ecb4090cf5df0108cad1a70402d9b70102cbf70c02d70f19efa5ef090c870f10e1a5a9ff
def q34 : List Nat := eval% seedRows 128 0 v34 []
def v35 : Nat := 0x746a706abac0c16d281d71015e9ff0d0b95df090a8b97cf44be02d5a202a0bb02a18b2d8bf90a209eff870330b70750d70414bcaf09b9b30207c9b70104a2b701a1a6001efdd761958c000988c2f7051d8f0515a08f0301af08b5da96029c05eff5030bf2c704068701029dff069ffe79f6029b0b83e101d89506fcbbd4038084c90d0660e702c1940207ff09c49302bfe007098aff02991ecae9ca11cfe403f30208efb701ab09e2febc0201879f0392a911c1b017ab0bacf409cfeeb303fbfa037f0002c1cf01f634fadd0573f70302f7ff0a07abe4a70106dfb705f60115d2df09c3fa08fc86b5258ac30419df0cb2c503039f065db70806a7f7010292ff1bd20006e7408c06b905c1e90903bec70606bf0350c7080192c704b7ee03cfe403ccb40f85bc01b0abb46dc81f9fc90fc79b0203b6a769bcc316a0bf032b88c76a9ade2588da24acab070294c701efbad40386e4f90702870201ffff0781940a02f0ff03039bff040dcf8f02e7950234f70802d3d0bf000aa1a70110d0e6c7069b0ae206a78a0b9591099bf3da0301e4ff08beea019aa11bb6c90d06a2ff011d9702eacd8a03ad8c84010383d8df12c884f8a8
def q35 : List Nat := eval% seedRows 128 0 v35 []
def v36 : Nat := 0x21af06e80504f6e701068c9f010687003ac701b885088ba2040a9cabf701959b77d6e53cf0b2110190b70c06b7069f9b07170907e78f01f0da6e930602af02518702609f4c899f0304c5d70104da970602a0871008bfff050abfef03ec9c9501dc8d0166b7f70403d19f0723eff70130e3e708ead6030f80e70207c087030289c4ff03febb8c142fd70b1be707179ddf021adf0607ff32c0a5053bcf07f9870d0f94d705039f869f28cbd2089aca01a7d6800a97e78301aee00305e29f0cd3a42bc408e4eb907201fa0206970101cf010ca701ecc205ddd30ba3840c9c8401370296e403b1f005ea0692c803bfc209dae89301c6d7920949cf0219bf0d2f0a56d70117010a99ef0853a825d306ff8003ebad74a60474bf05e1840401be876f9201ef91fc01dfc0fd022ffb877cec840df7d81ed0890f90a802fec61ee9e50205d5f7e7026ef70601ee97010cf3a7070893c737b5b4eb01d324e7ab0ae3ffe00481860003a9df01eabfac0192cef30143a0977a0120df01dc80b10287a4f407edfd0501c4c8d701fbf2cb01d91fe10070cf00018dbf07b2ac039e0206bf014597000ad70202f09715edb1f4fd
def q36 : List Nat := eval% seedRows 128 0 v36 []
def v37 : Nat := 0x12af8ff04edc0eb0b029d888f0c04c6ffe7070f0001949f072abf0c01e1af0004d8e70a0487c70228deb7001bb282af04f108d69d02f505f4eb01bdd2020d91febf0236e72dd301e4920004a7e7047f030e93cf03cfb8010ea28f44ba088fa905e4cc810218e7c736e202f3d9e40481c3fb030191a7089ffc01fd09acf316f9e1c4022cf70901ff054f8f0701d8a701a6dc030180a7010b8fe7000f0407ff0b4e870202c5ff0806d1ef0186b40fd2970508f5bf02dcb90104a0c70009cabf02b980b003feff960319c9e701dd9f8b002384bf03f6d2b5047aaf028eb50208f7a70dbe02029c8f01caac0101e3d9af0f19a8cf040aefd4c70bfbf50ce3850219e19aff0105d7030bf70167bf02a2a56fe8000bc1bf02f8068bfd0015f7109e8d0cc2c1089897f803f1d6a9043c870a2a9f0960cf0201d1a70609f7b70cf205bbd9010780ef098d990489bb0dc8cb01aaf40017d6970bef8786778b02029de70408b89f0003e7af020eb48887080bffef0b0da587019df20907819f0102fedf0201a9970506f8b70303fff70bf0de8b0301df0701a6df53be0a13cc9f0b0988f5e70601af18a4ab0320a7030ef702088711be02db00028ce70115c09f0522e71897cf87b9
def q37 : List Nat := eval% seedRows 128 0 v37 []
def v38 : Nat := 0x701df8f030782ef5ba406e9bb0525ef0154b70b018e9f1fd9eb0306feea8f7a2d84c401e9b2c802a41df8c37b3cd6bb04ad9df9077f0a57ff16b79501c1fb0c1caf2e9f9001dbe0d102129f091d98df0201ffff0c95b4910503ff02088faf0203e0ff03059acf0202a7080399df0204a0c70a0aeed6bf04268f020397051097022709b413ad14c58e09849c0509e7020397050d8d8703c1dc07a8920c9da193001b9de701cf9dba016f0703870125f70199aa0201d5d701daf503a09206bea2039ea914c2dd0fa7d903fba7f20addac6ff801d4d207ad8f8806d6daf3003a97108fba2af2850de1b28d0ca7980acee6bb5a9028dd0217a70a960218a7970010ba970abcb00dd084a50bf88117c044c40ae8891093f4c21c0061d702fad904abac0578b705038f0d270304bca701b3fd09a4950321c70205b70ca6f304cdc004c80abd950d94e3b40fdeb00a099703019b970106ef0211a4ef01b6c2019c9402d4778a0101ad9737b9c90e01f08701eba409fcc50123df04b90601abff014ff704a096c3020291e717f7fd019388d302529ddf041ba2f0fbbf
def q38 : List Nat := eval% seedRows 128 0 v38 []
def v39 : Nat := 0x30e09a0701a8970001cf02d4b6030df6b68700038bc78f3ffb01fa19dd0012a4f703f8ba12d99301018ab70602ba9703fb0ed6c40510f1d7a70301a7bf090ee6df0505a1970728b9ef0333b691ef044caf021bf1d7014f14e99610b0aac30109cc9712a8d90106bebf000dc7b4b7010ec8970cbc8a0309d726d26bd50105d0870ddcbaf0075283ff028d94a821fd85c50dfcdc81104701a7a5990f21a0c7678b9b07099fef0505b6df0303f7f70204fbd1bf0002d287df065df78704018fbf014f0270f701ffffe504dbb58b028c0044d1a7140df7870593f30903ff042c8f0d02870a11cdff0a0e819701a9ab0555af0efca201528f0efce8c52181cae90503c700079f021dd70015af03468f013def053b97021a828f09049bff010ea5871f8c020fef0903d48f01eee40acbd20202df059ce5c0028597e9013d81e70180bd029bc31bece50205ef10c30016d29f2aa7e30101b6e887010992873982db04caeb8d0d0dc29f02c40006c704ca199936b107039fff18e38a07029dff0a019fa7024aef0294f40a06aabf098dd0000c858f11fdfa020184870378ff0b30c5e7096e9fa7061ebe8f0002dce7020d9f8ba70b7397087f0385051de28703029a870149f080870a1dccdc93ff
def q39 : List Nat := eval% seedRows 128 0 v39 []
def v40 : Nat := 0x20b92ef020abbff1dd7c003fcde05d3c7890114fc8f1f87da0295cce1010184f6cf02e388c20112b0c735d8bd05d1b5950f814bb902b9c50ea5920012af05b8d202ec04018f778d0215cda4a705029ea706fea00d01bcef01e0c4e50816f7020787f7090eaae70325af0516948f0194d10b9dd308ccebea0412ade7005d90f70202a2858f0201fadf2ddfb50887bd0005c7a1cf7caffd0b02a70811d78736e00abd02b9d20187850457a704abce0002f18f02048c8714108f02dc01ab0208970001e4cf029ba20733bf0bacbc65ba950a33c70301f0b706029ccf0a0cd3f711deedcb073887bf020da6c4f7128cb5d10f048f0301ae87092284870101b4a714a7cd11c6b0950a03cf021fe70217ef0201b2d70221bea70101cf2294026b9f003bc7050c87000ab9b70101deaf0ff9e20485ec04e3b7dd04ca3b9505dd02c3f805e1e802e8b20fddbb099303e6c426e30331d715b1c512bffa0ba8f7f905e69daa0745e752950a0188f7020fb9a70499ca07a7ea0383048df903d4f2108591020bd4af22e308969902028fc702a60c1efcdf020594ff0701d3c4970107bbdf0fa0cbda000addd7040d8ae5df50900141b70302ef0322effcc9ff
def q40 : List Nat := eval% seedRows 128 0 v40 []
def v41 : Nat := 0xa05d4df28db0415aeaf02c3e48b0011e6f1af0001a9af0627ffdf01d5e10310eb829f34e40002870491a507b5eb1fc3d3071aff0617f1870119c0a70bffbb03bbe90b84bf0013f2b6bf0006f3d70804c5ef02b10184a40003f9ff0688ab0011ef034df71187fa2fd0003da7e9bf14d08420b6ac06cfad13c1bfcc0416ae9f02039ad702029706ebf906039f0712b3ff05dd920101a9df0399d2e01094bbc30201f700068dc70ce1dc58fac70420ef040ecfd4ff011700018aa70038bf0520a70103babf0207d2e7020290cf0302db970ec48c03048701c7f60118c6af02f9016f02e7d812d595b80915cddf1432e7018894d72a83bd0b01acc7145ed70001c1b7120f81872b8201c0a813ae2eb10d86f904c1dc0113af01039f015db701859da30c40bf0b0cef060b8be701bcb913ae8d005ce7049bac0003fff710cfe70008d7d70519af9f02e185a90526dfa73ad19904cdb501c69202a7b08902039bff0002cdafa70401bc8f159abc051afacf0103b5dfe7020ec89f17958a02e6df8303959de601039f081699f70707f8f70408c5b71194ea039601670bfbe10595bff438bd16fee909a6e821a1c79a0bd00005d70ca1010cd9a712bdc912bbbce8010189df064da70340b725b5bba9ab
def q41 : List Nat := eval% seedRows 128 0 v41 []
def v42 : Nat := 0xea9e3043ab4b7060bd7aca7022cc9af0345af0703f70301b4cf0706dac4cf0291e501c9e4067f0bcf8b0008a7000688bf0011bcc70818b6ff0797f246de1aead40383b5d113fbf7e052932891c211cb88ab7d1dfe60e201df8d0284da0fbbf812faaa01bfe101e085021ac9e708c80103bdd70c948a0016c9fc87053e870420c70001b70333bf03018cdf0f1696e7060baf01c7b308eac003ddc205b9c002faf501749f0104c5f718cdbd058db9050b808f0503bf03a0a047a904a5ac028fd40209dfff0503dbbdef0103b185a7021d8f02f5ff8011d4f001c88a002a83b732fde007a5de8204b3e5f90201c1c7015fa7034fb700038cf7042a828f0003c7040dbfbf046ee094f702c18210fdfa32aa9815ad8788086f010481bf08a6e61bfd0edccd060ea38f0202af010ba3df011eff0001aaff0802bca70396891898cb03af9904a5bac20b01f7c704c1a4d1010196b7df0490dcd819dfd10792b6b3039480048bf003dbc206ded3007f8f0206ef16eb0389e210e1f903129fe72d94a7811de9b30c3ddbff0701af092be9d70213e5c7af090790a7000af3ff5edef00801af0529a9870c13c0b706408193af0101af0328af0630b708219ff70829d3bae5cf
def q42 : List Nat := eval% seedRows 128 0 v42 []
def v43 : Nat := 0x1be0001af020d97013cd712e30202b98f028fde02cc8c0001c3ff0a06d88f03dbf90202d1cf0601f88f0203a6b70904a3ef07f6050487019ae50503d0d72af0c203cab9d40215abfaf716b2c50c0398e70e1cd7a70f348791af06e5010ebf0220cf26850406df1da90a78f70c01a628aa05bdb00bd082139f8b039c0cf106ab96031de2df33e8010887a71285ec0cda83e403d6b0f807e39dc10662ef0073f70601c1970018f2cf1298990adccb0201aad704cf9916d0f40102f29f0019bccf0382a1031efbe7139cfa03bad1e802b4d086128397e80901cea7001df6a7001cd1cbaf0860e7020f9e9f083dc8d715bfb617dffcae0402a70344bf020fa4e7041ae8ff0d1292ad9f035bff02ad840989e328d4bd0803e79f0020b38746f602d874f90101af04bd8905fff90004a5df0007ac970152cf0157e701f5b201818402018dcf03e1fd05be8010d8aa900103e4e287028197f101d18830dab32099c61aadb904019ad70b0b9f12169ed715ca042ff70013a702dc047a870202aecf06dda10207f0970a89890604848f1701c0c718b8ad094fc70d14b1bf09fec90308ffbf07a9cbc301fe84cb112f8caf0150c3ef31a9ab2df78a012fe8bfffff
def q43 : List Nat := eval% seedRows 128 0 v43 []
def v44 : Nat := 0x15a6dbb901e1a202d5a011f1e402e18b09b0fc05900210b3f70102b4ff3ab8ed1b99c9c017b0c37827e972a11d8a0ee6af030897af1dec812097b4a27c04cb66e50ceabe02b89b248e0301cc87035f21ae04d9d9000194e70302efaf15b0a60406ebd711facb2dd90004c4e704dacc19c0eb1680abe304c4afe924c601dc9c0628b3b707f20308b0c71593e60302a70502b9a71ba3eb0302a3f7021dae8f36bc0fbd850308899acf0002a6a1e706eea528fdda1fddea0301b0d0e731b1fc0304bbc3a73587e20308d7c4e70102a8b70d03d7bf080f010a93d70707ecb70524870519cff70e88b50004b7cf01d8029de00003de9f11ffe60c9bf403fc05fbf236ed86ed078bf807d4f802d2c00ee2cc1aa2a0d9250144bf0194a906ed68fc0464b712fcea020cfcaf048bdb04b88006b7b90388c0139ef406ff82089bfef90103bef2df558ae108c3c98b030585d7e73e9908ccaa07f99c04b8e22ab1f32dd9adc303019cbf04e18d03058cdf0213938f0213d6df1b80f812f59604c6d1980aa4e801289fff01079580c7019c8b890832d7039fb0bb011ae2cf47bbcc07d2dae40d18f79701f20033bfccb9cf
def q44 : List Nat := eval% seedRows 128 0 v44 []
def v45 : Nat := 0x8ed0304c3b706b6e60008a3ef03b2d9000ecdcbf71cfb80015ffdb70024bfcf0218d7870590ab01afd101b9f7840202adb4870a9886931301e7ff0d1b97e7138e449101861a9602f98201bacd021bd1b708119da705aee20308f4972a017f02d821b7fb03888b1017fa8724f3f4208b80031ef8870202bee0873fa2920601f7df1a818caa09018aff0603ff0a01ea9f0003ff003cbb8f041bf0f703810193c5c0f10890f00bae890004b6d70ad7b90501f70cf4023e809f01c49601f8b001e8da08f7d4e004eacda21bcbb0000bbf010194c69f15fa03d8ddf009cdc5a10601c3870025b7ff0c088cd75eea6502f7f60b02a3ff0b17df01b7a20206bf0590d11583020697b713bfb3050b83ff1ce1c5e002a1dc00778f03a3a30214f6a70108fbc70a15ec95bf024a8f02039f015dbf18a8e900039706b902989602ebd429c4f5020abbc713a801e1ad10990013bf011bbae703b5da0107afbf03d49105e4b217d9d8e45e818603d1c8800204e0ef01d1a90306870297dc07edf9032fd7000796df0ecdba02d7e10508c5e09f18dcd903d5fa1c86cef415e621b09a0ec8f400479a9f3980fd03f8f6f11790eda638bb8c8df8
def q45 : List Nat := eval% seedRows 128 0 v45 []
def v46 : Nat := 0x10bdb80380c20d02b9c704c5a11999da04c3b9031fdb9f0dce8b041cb4bf29fc9b21d5a8cc01bde60261df25e593051aa9f9bf10c6bb0104cf0187d450bb014cb77c0283f40dbc0041eaaf16dd8c0bcd967d0106cf0ce8a61be5a8980447cde705cddae63386001cd702cccb090f0102d1a70a82890a01af0f01898f0901ced70a0ca7ff0136a597040393970403ede71ae9890521e5f9d70360cf0867e6a1f70410f7095fa7012fef1093ab01a29c51850326b6970cb7f603eaf5082acfdf48990528a78f20b596a962b817a4042fd72d8427d2d91097da041bb285ff1cd2f103e1d30cf2021ce9a2d703e4fcf009affa1098f213a920af9b0443f684f711c9b1063cc70502c2c70e0c9d870b32a1e7060f021dbf9f070481f71cfd8a0209df838f0128af03d6ac003ea7ef0581d7c1031e9e87023ee0c709429eff063efdcf007f03fff7e009fdeab01901c087161ec1af0626ff0b03d7df060c93e70d13eca7091c83c70101fc870280be0a11aa9701ae0aa69a022f8f01a9ab0002d5a71e96e3880066a0e70e41ba8f0b40bdc3870301af0216df0564ff019190027bd70576a7000be0870c07e8871eb8ce011dd1970a8fb1013ebcc4bdff
def q46 : List Nat := eval% seedRows 128 0 v46 []
def v47 : Nat := 0x106c39725f2b00203b78702a2030d9d8f028ed1099ad009b980000b89f6df4ed7e301bca204c6a1e572d6a505f3d001fb894cf9b0079db2800ba0f1ab0006d9a705e7950ea08905a1b52ba7cd946d020acf0056df02329f22ec86061cd5a70a40c7070a870122a8cf09f9db0deee8059de20fe19b040b919bff16011dfcd70024c5e705c0bbe92095ec0003e1f7021a82870198d0cb0ddb0281e80424e7013ff89f060485c0b77b4098d9000bc1c1cf041feaaf058a01569f039df001faa905028dff0057970cccc204be962be2000696af0102e706b5a203199fbf020ff7034bc701c4d60206deef0903fdd7038a9b0814aa8705b988102b95af0197b8238cf6821bbaad0b670504c2d72695ae051af687af03308f0917ff033c9f0202dd8705139743f3f601b7e6000180970137ff0114f88702048ff701239bc09f0ab0ff0803f7020d8f07529f072be72dfbb7064baf07fe010699e718948d0104abbf22ffed00508f0017ef01b2d8050be1ff0909e8a70011d29f09e18ee232060ba714ddb90129d700028daf068fe3209dca12b0c5813d81d945e304b5edf80bcdc78b0444bf4ff30602a70606e9e70346dbeddfff
def q47 : List Nat := eval% seedRows 128 0 v47 []
def v48 : Nat := 0x8088f0401af0502c19f084ed7b728ab01d1a3042a8ddf15f0ab049ab89254f0f423cf86c50601dcaf0f01ffff0a06d6d70449fe8f01abb3091f0221d7a6af03ff8012ddc1010d8dff22efae0802a3df0123d2ef031c9dfb9f000bffc6af04c914acdb046f0c96c604fad4001ebccf00639f000ff704810955ecf77a9185830027c6c6cf199ae801e1e1000df4d720b1ab0504949f278fa0b0169ffa2c998d1d938bd206b90186d20001f38702018f0116def76001cc82508c24c9b6032ba3b708f8b805c68213a816a4d802258eedc7053196b7090799ff021ed0af01f32d8903d58905c5830fe5d90e0b808f02adb80103c2870115e3ff002ccf03189f9f03019c87045fa70eb9c50326d1f705caf4b9094fc6cf33af980204ebf39f03a8f08322f8ed01039bff40b7e301f7feee0798adc40cc88ffe001ca48f010ecbff0909d3ff1303888f050d8e8708d8038cf1042790c71fffa10a9ff39d3be5e004e5c00251939725ac98ba1cc5e6e90483000cf71323c609d0cd10fec8259ab3c10308ef0e57de5cae007ecf0135b7005edf01018dd70380d001f391030fbff70006ec9704d6ce000589ef4aeaacbf88
def q48 : List Nat := eval% seedRows 128 0 v48 []
def v49 : Nat := 0x1fbf8c001ba1b70152d6df0136e3ff0105a2859f5fe6db3a87ca27cc8ef114aed00b98d928d8b579d901a8fa005fe6df22b1bcde0ac115c958f403cbcb0201b1b7069bc01392c82ba5a009b2ee010f23dcc613e6a9018cd207ba881bfbe026f8f6b20698c490037f0cf7e70704b3a7070e970334fda724f4d3017f021c8b8f067f04befe01b08c06a4c903aeb30305970003d8d7089f8c08b3a4003da1870af3800697f98807c38afe0202e78f0185a0b90696eec10ba4ad0051ad9f0989991cc4a80161fe8f0006bce0870187eafe3497880135df0405cca7000dfb828707778f028df4046ef70147df0201a2ef02ea0982030289ff03fc96000fbfef43e093738105db8634fdfd01dd9b85d033e2a603aaca5c95f802f7c02ad7b9900305dbcf010ddf0610c0ff33c8ee040f071498a4c7669efa089a9bf8038c820e9e93f80183c00101ee9f020bef089caa1091d22af0000af7ff0106bf29f10802818f003687010ce8af0106e700029af707b29a0ce1c15999899601b8a9c9127acedf0901abff0428a4eadf0bf1a016c6f001b8b5a10a26d70b57ffaf0426d6b711efcd93168af2e101a9b90ce09154d7eeecb8
def q49 : List Nat := eval% seedRows 128 0 v49 []
def v50 : Nat := 0x102f5cf0101baef0007a8b70113c8f700108887010cdf8702f0b913fe0103848f0023e7e70603fcdf0a0bdb8f0e499baf0cbfd9000686dae7032bb9afb70906b4df041ffce70109d2c709369587010398e70767e5a5cf2bcbb90662ff0001e4ff000d9de702f48403098bf72291d50318a8e710f0e6c111c9b1f20ee2b8fe0302a760cd73f3013191bf209e0ccb90060ac7778b1ec4a903e5fe019c9c28dcdc0d89e60698d10132dbbf0102dcff309ae7ee0395ce08388aa727dd9c39ada68c23eaba0709efcf0932edef1ed68836c6c6002fce838f0c2afd8f012aa79f093c87af23e8cdb90001baf70901a700270c65f70ad78e020bb1df060dd4a73ddeb101c0a20501a7001bde9f00278f050194f70ed1b416e5000be7d726eaf0aa0106a4b6cf005f91bf0302f6cf00409fff32e1c04bcf891004d88701cedbe906038f0929e5870303f707fb0af925cd0053df010687001aceb7021fc70503e0870b9db1068edd0604eff7021bc08f0404bfff030883c701fff101fbf803fffc1080d80fb9e09b03a0a085060193c3f76edb8d0b5e94df1fccb10501bfa762d0c901ed99003cd2c707def5bb0259cf0fffffa60603dca70a59aabf016adf091fe7041ed58f020fec8f03fff45f9ddaa09e
def q50 : List Nat := eval% seedRows 128 0 v50 []
def v51 : Nat := 0x78187c005d6c83083a1e1459aa01ceafb2a908bf20101fbf70109bbdf24b8b30208870108a70037e195ff30a0b9138936fa10b2a83ae2b30140ead59701c0a304fa01adb318e2f90104b3e702de0414e72ff503a3b669cce50311f4a727adbd040ca1971fd5900443d5bf15f90025c9af0fdd8926a7c2830edec8c00148af0bd3bd0606e700258a97032b88e708d39b05c0de06e3a805fecad30d54cf01a226c8000ac4c769f3bf39c8a307019397239fd606019ac701899904c7fa007d9705d8cb01189f8710e3c4e20402a7208c8f44be25b59102069ebf08ead3ac37b7fb08f78b880470aadf11afd7c90ca89d00018fe70204e8f70d6aa70bbaf1090dc3ff07109ca70360f08f128de6029fba09de806e8f83883bdbb934a6a8a9560003bca7010bb70401d1f701c8e618e0d03dbaa500019bff2fe2e603119bdf0291e10c859019ab859908d6c6c00002f48711dee0811392fa0ff2b3000db3ff2193ec0330ccc75bada5ce7aae0435d706119f050990971bdd8e1a82810019d715e6850114c69f0030d5d702e88b0fc7c301ced5001b98d7109bf99d07ffcfb12d90e90203f5ff010bfa8701f1e18213aa4388d80205f4caa70ae0ed0101c185df0fadeba10d2ceb8f0109d72d8955eeb50466ff9892cf
def q51 : List Nat := eval% seedRows 128 0 v51 []
def v52 : Nat := 0x111f89729abae1dd8e4b901f0a540898001bfc6ad0107c3e70270f6df0280b1e00005da81a714adca890905ffa719dfd71137c1e70001cba70573ff04019bc702c5c0003c9eff0711abbf15ecd1000480870210e5e7029b060189c703dffdff0740f6f70602f3d700058c97032c8bff48ec8004fffd047fe9ef0580968502358082af0b778f168bbf03018ef70c0bf08f51a3bf066c8f870405f7870302a7b1aca70b90b80604e4a704c99002049eaf02d3f01bfae019d202ec8806ca980fb8910605928f09ce0016cf016a9f0ac39e2bd7f31c948be102728f01f0fa38a5e10101f5bda7021e8e8f07c3d1a23c9fa512dda5c114a3a9057f0601e7e702dd92045cc3c705f4c00ae4f1bf0d0fff0b07d9870390e20985921d9ffe03ea8813f69100049df76fd39538bfd7b101ee9324bc820d91f30510b7cf022bd8c7b7080198a70050b726d3038eba1cb1d3000f0b21fef723fd8218e48b039ef60dfef90c00039706b802989000039701bdfe05270526bf002f0fde0125c8cf15a3aa02b5860231f0ede706d0ba8c0398e401a6dc05349f2b8a32dce60ae7c80204dea716bac201b0954d97fd10c6cbd903d007a7a8003889da8f67c10345e2a71fa9db44b78c71e5b381fa
def q52 : List Nat := eval% seedRows 128 0 v52 []
def v53 : Nat := 0x24ddbdb82085b88829d6a5037e8fb71202d087408f920ec9fc0076cf7b85c901f3a08a00429fb487748a000ab6ef0fbdda1cb2ae7e0134e5ff9707fa830203bf017cc7003a8f65d30104c0b70405ff04f3970db5bf04029187099786000fb1ff6bd1ca10ae9e2ebff811a08d22eca90043e2a2870299b10db2c30e88ea0692c10c0293bf0401898f1af0ed006ca79f0201879f75ce41ec95017f000feaf702a6e00df1e90344c2f6ff01cf989db80120a9870653f7ff0401a8cf018fba1383e3ae002eb9ebb702d30150a58f0902f2af1d97b669ffa835f1bfd60cf28134ff8504078eff0480ec2b9fd30219b5ef41abeafe46d7c903dda00187e9d69005069cf70604870707d3e772dbf71010c28f0f07c5f70958f88f0201ffff0285b50526fc870055df0014d4ff0114970303ff053ebc87010198a6ff13acb0d93ca99e08feff9d05028987040182b6ff003ca08f03e0fd051eff073da18f0180be090582b70278b8a70180be0044bf01c2d6820006bda9e70101bcffb715edbf14818ff60303ff050196ef0557af0505fe8f0103ff0339fc870c41ff87040480f70b2494972abfde3c9f8fa001ca9d9014089bdf0790850a77e3af093ec4ff030180c1cbcf040197970257af25d453aa018ebe0302df031bc7ff0897e62ec4d00109d3df07e7d57cfab0b0da
def q53 : List Nat := eval% seedRows 128 0 v53 []
def v54 : Nat := 0x2188687003a8f01179087056ce59719c6a20395cd16c7a1001a9ee715d4f1837b0101a5ccdf4ad9b2b83987b09a2baa3df90123e77280498a8c4a9fe1cb2b000583e70302a89700029ba705f8ca13a58d0160b6ff19b99243f2d206ba1ab3d81fe2d80109d7ff1992aab609f7c4d90ce6acd018dd8292013af7b7048db8053c87000ca5874ddf8855f4dfbd0002c700148700028ea705e38c011d81ff0407bcdf0603b8f704518b9f0901ccaf004bd70a3ea09f07ddee1fb8e127ff8816b2beb8000180c8e70bc59fa8024e938702a4808304098c9a8f01d8c2fc01a9d816a18a8e0a06eea707c0d30826ef093fdbbf0001cdaf3ff509d6a00499b0128cb10281e317c30006a28f0304f78f13e50905fcf703c3a41307baff0009fc970635a487010bf718ccf104019ee708929b0110daff149fab042dffcf0fe5e2094ed5b7019ee50206c3df4690e2a005029de70ddec9022fffef0955b1b70002a1df023ddda703f6f235afdba20726870186d7cd0004c1c701f49b8f16b6e10701eec70729d1bf0101bebf1abffb0784960131f7e5f714959c8800109c9701ffd62fd53daed9014ef6d70001d3d707fe02d9a803fd3ffb862be2a1020af9c713cccef623819204cc9612b28b3accd263c7f5018ec1f9f2d8
def q54 : List Nat := eval% seedRows 128 0 v54 []
def v55 : Nat := 0x6bfbf072cb70105daa7019b94c8169f801ad7a3a4000cee86af65aebc0ebbe110baafc01cc485c022dba80197f8288dd829f104a9ce1af2c42ca0960301b2b2a8b704e9f2880001a7f8970001abff4effaded37bcf8039feda00001a6d8870501a6df0055af0424b2c7ff01dcabc2e20877eecf01abe8ba0708b2a1b70948c9a8e7010681c70244d08a97002ff6d7080ffe875080860030970301c1b70144addf04e7d00004b762ac011ac4e7128dc32bdea506ebd34fc2eea62df19608a4d90cadb90eaa910217c59722a60025c70124a700168711bfbb0503c1974998c101aadbf801f3efcb9a0107ddaf3ba3cc0191d6ec4e97bf8900028aa7020acf9f2cddc228c3b62ac3f6044eb5a7970c80fb32fdc83ab3bebe01fc9e0601f2e701f601d9990ca89d0202af04b57bd102d5ae77a2b003170402b4ef69b28234d9e103f6e14a99c2c162d48a0d68c70808970603c1b71723d3ff0123d08f05d102a408a10295c21a8aa1000d9fef099ca80c02a4ff0479bf0db69801d8d2089ae9010182d74da600049887138dc70333b4b70be8f827e2d11a9d8b0ee0d7cd019f86fe03e2938e03dcbb9c0060cf0c9589802cc9e8000dfd9b8f041980a88708039701d18fad1109c797001695df090199a580bfff
def q55 : List Nat := eval% seedRows 128 0 v55 []
def v56 : Nat := 0x138c0870507bfff010b84d70981c80804b705f4840681ab0033feb773dffa011cafacff0008f28f020880adef1fd09105d485920b0fff0e04adef027bc29f02fec5003ea5bf0ad6910179a7ef0fc78be80001b4f0ef005da7bf1de4c2fa1387b10701b2d70627b8bf030192cc8f0301deaf01f9e2e30a21d70eca9f061def360103dbf70802fd8f091788bf0520bfc7001abbb6ff010e8eb7080fbed715fe8308068fe731b29602318e9701a9b4852d93f25c9687bb44d4de5188be0101f38710c58b4694cecb448a0cdd01a696078e91149602e2e513f9e1019c80ac0019d1a737e7ce1ef2fa7f9946e0f44fa1ec800afe88910702f3f7003eff02de891ed8ad3aece70a0a8f0202e4ff0a171202d2e70232b751a4b40181850794a802a2b005aab815e89a3d8bf80402dc970035a5ff0be1fe0790ec05b8cc000e9eef08b3c90215809f06da8b0db4f0e808b5b02f9cd103039accef0be8a69103aef005ce921fdc8b01eae2f069bce00010a70b8c8007fed28103c0ae8010baa3921efbd8f20101f587789203a0e0020f020bef02ed9502d1b5040f0bec01b4988b0001999774aae103bad28bae028aacf855afeed938920fff9d1bf1d8020c988733e99704339a8f0309cdf71ac2a902a001b09adccf88
def q56 : List Nat := eval% seedRows 128 0 v56 []
def v57 : Nat := 0x9b9b2015c84bf029be406e7fd318888a10168c7ff0004829ea7010ce8e7bf01cab6e8070ebca4c711ec8ea20280eae10b5a93c716a50002a1df035a970691ec0012f1b757aef51124bc8f010edbff1a818a15f4a70916fdcf0cfd2cc9bc43c8fc0762bfff029a9263c3d8820c0394ef085ce7a7030ce387025ff2df0709a6d7033ce69f1febd80301cee9d3b70697e30102df0232d70103a702029aa70627018fbe05d9cb15a3ae1ca6e20996d822fb9a25eeb020f6e014b3816cde9843e6c8b21dd4dcd8035fbab745e2018ef01cd88a0197f10443bef76699960077fd9f70d2fc04528487100adcd0df0683ca038fe7d85187e7e509a6d2030fff97042ae88f18eebb041de8870bc4d3017480f88f020ca1b7015a9cf73cca8a01c49605dba2041bfdd7034befff0410f3875f93cea9059db3468db60156f6d70848c795c70002f8cf05098f2693a10001b5c707c7c50724d7870508ff070196da871605029f031f02c0810741ef10f5a315ffdc1685dd25bcb24de2fee00307ff0003ff01c293e101bde0e20ccddccd22a38801a5dfe10d04bfff120f0b1fff3d9ef5084695df00158eaf08856ced0288950602ab8702d652990201bfe70304bfb7240124bb87079cee0828a89f0901ffef0404828f0801bffcf3fbff
def q57 : List Nat := eval% seedRows 128 0 v57 []
def v58 : Nat := 0x9ab9519bfe80e880009c1f726948003f402999a21c7a1960225be9f38d8f073f7d4c001ecddad018bc6980309f6aecf06d2fff80adbf7d050d984c50128a9c702d5a136bd95549a98d502878a03f4f10016f2af019cedc405079ef701f497800001b39f6dc2cbc10faaf039a50181f6e9e803baaa3490da0002a710c8a004a505f4be1df09157c1a61bd1c353c68a18b0981bd8e83987aa0311a6975887f9d6000f9889ff02f2a2b0000fff010acfd701019fadff0dbb07c2e90d909a070dacd701129ddf0591ca3aeb960c0297af0190e50308b7b706e0811497940105af52b69c0001ffff0304ebff01e3b58b0c73d8af20abd5b01001e08a970face1cb2fc5d90196c5f811ebf88a0301dbe88722e492f80dc48b0602a0ef0217decf16b3de060f94870720b8970002a7010dc7f75399e20506ebff0001a2c3970040a5d701db8bcaa001900145f49f77bd8a68cee6c80193a80003bcff029c04c83df99414c3fd0429f8b7000fa3872ea0d10751a79709ebb221a3daf00e83f9c80101af86bf012393fcbf148a8fb815a7ea0da0e100158faf39d7c442d5bb5dec927aecf801b5e2bd8c0903ff01e7deaf2685b10d039b9f0604ebf7000db8ff1ee69805079de70914bc8f010c870330f08701039bff01cfcbf7c88d
def q58 : List Nat := eval% seedRows 128 0 v58 []
def v59 : Nat := 0x43cbf8741bd8e04c3b9ed1103fff70979fe970481f60707fe87024ad4e729aeb17c8fef810c03ff1fb4cf1743c7080283efc8df016bf70205870bc2af0305a6bf0be1f50701f8df020edf09c503fc0003e18f03c3c61f810005e09f0009b0870001a1af0325e6d7067cc5a71015b2ef0017cfa7010d9fd704f3e23694b616d2c128abbc3515c2289204128ccf1a9fde0226bca8e71a9aec8501f7fcc001ffd3a001fa99991eb2e9b413e8dae40e279eff0a4ddc870206c58706049eff08fddb0203c3870410c0f71eb9a13fbf800243919f159ae843be21a4ca1209f08f0501a701feb1030196dfaf01e48cf00afbee0801f4849f000a8a83cf01f7de01f3eccd688ec8800501efe6af778c04ceefed9a0ad6c811aa9403bdbc06fee90e83d044b937aff40002ff1ad853899901cdd8c4249afd88001399858f0203e1f705b5f6b80ed992e91395dbd513ada1a10603d3d701e8de01bcd3ed1086f01acbb0158204018ffde7043bff8f0ef5dcde01aecc6390fcfd09059ae70188de9e0557b1969f02a58c0317019aa606a59b039b01f4d216cb04e29448fcaf0901b5c08f02b4f62ccda302ffba004cff5d02be6981c215ecc83dbc9102e0fe70c79a9803fd1ea5c427918818d1de01e5f6d1f9cc
def q59 : List Nat := eval% seedRows 128 0 v59 []
def v60 : Nat := 0x213bf0402e99f0501bef703cc000299f713e50b8186026e92870104bbb70199b1fb02c08c06a9fe03cc04b7ca03fc002ebce723b8d827caf8f901f153a2a13f8500099cf70199adb8129de2003883876bc4810192c98046e7c58101078708f7b1e81d92de881c918af50008d6ff21e2a2027980df0139f8871188a90112dcdf04f34ebc3083a950eddd7a8db001a5a6d903bac1fc0184d1e981000dcbd701e5f20e978d006cd0bf001c970203a4dde766a792e40002e5bf01bdf604cd99040986bf02e1fcb946fcf54584a5738ec1fe14b4ab9106a9d00104a3df16b9b626e9a51431bf8f02709fff0744e6a726e0f813ba9f0005b7a70113cec7728efa0618e88f0bf48513a2d51394b95ce8f81491d4820271e1eda70276d39729a7da039bfd0364e79f0288b5e8039b81da890c0389ff40a4870506c587019c9b860184eb81a47683b828d8b06dabd1a001dc85800cd6fa03d080028c8da1018289fd95028fd1eab82cc5bb0b04ba870401af0201aadf000a8a970503f7063cc70309b7041fb68f0301dda78f043ccfff0339fcff02fc8027fd82e60289afaa13839eaa73b1dc0101fdc68f010bbbf772fc95040283f9b7010289af01fdad0436f1f28704868e81019bdcfd01d3cdb50c27df0458af0301d9af0732e70673f70501fffdf8808f
def q60 : List Nat := eval% seedRows 128 0 v60 []
def v61 : Nat := 0x2a8d60301d79f0528e7083bd39f1db0a133c6b9000bf68f23919a34d6ce000489c70a0196fd9f31abe83ab190a03ed0e00aca84cd040d80bf010bc3a701c8f2dc19e5908a04e0eb02bcffce30fe99fd729395040398c7011085cf0cc5d21fd08350d88d0d0231cff70a04dc8f1ee5e30404f7f7168bfb0570e5bf0301c680bf288b980207feef2580a1022aebc99f1ef59815abf00289f3f8880183d80402a8ef05aeec0184bbfc0194c7ed9829a502e08d0103f1ff02d28101039f0006bf04eda20571b697051d90ff26c1fc010b9397039e29b4e909b4f5031c858701c7d098428bd4c803aded901bfe9f9a30c2c0b103298bbf7f93ac06f5910383e210d3a102a0d7e401aabffce10002a4ff2fa1a921f08c171bf297011dcedf01eca1ee4193a54ff4891af6851ae8a92fc3bbf114f9c3f00cc602a4ffe504d192a801439bddb725980106c70403ff03909008e08c05fec614db8c2fd7ab08cfad15c7fc090cc49720cfe5025e9697070b9bff0118d7b706fec385097096e73b8df509b7fb1001aaa8af018cb69cf3042ba8cf52b5da0179bcd70a25fddf018ba6c570b3eb69e3c8860501a08f050e919f011faedf01f1b09105cffe0387ad0608870203d8870460870504bfdf4e80ae0304bff70dbfe900018cce929f01b38e029de0bcf68b
def q61 : List Nat := eval% seedRows 128 0 v61 []
def v62 : Nat := 0x33cf0a733b5ed38d5f1c10208c1ef03aef019a6970108e4f08f0fced6ca2bbe88a80111f3ee8f2694a9956f9001f68e03a4d80907ff01b394f90323e7011f0823aca70fbff30ae4850001b58f87080182b4cf007c8703aec806f6d1be9901c395801cda22cbe901adc7a9800120808f13a19201ebccf911cbb42fed0103d6970340b70bb5980005a8cf0bcfa81b898e028eeae00046919daf000b9298bf0291e00193ce59faf991010bb0b716e798138387011fffe754b788003ea6f708fefd20e0e00032d39f02eeb1a7830c02d7f1970206dbf701019ea3e8a700019b8fff01cef802f98105df9208a9b8fc0503f8870406d9a70101a3fadf03fffc85be050b8b870801fcdbaf062d828f09029affc714dfd6ec01018da8f0870402cfd0e7000186dbb7cf0fe8dd4eb7850512ebf710cd8a01afb2e2029f8686019fa8a6940105f75bc7ee27e6bd07fb32acd80ea5ff01018fc3ff03eabeeaad02999d90000190d89f00019cae878f01a6de9c27f8de188b8d0287e99d019a9ce4d90187beb903b9860186f4c9029ebfed27888c00729da5c704039df701a0f133cc079f8b01fbaa02b384d50198bcd301fcb9048ef959f18106aeaf018ff1f0b00697e08c0701e4bf020ea7c7064da709d57b9ebd060c859711d8e90213a3ff67989401a3010bfecf1cdc8c0286ec8f053ce48f0f079ef70224bd9f09d3f802b4fb959ffd
def q62 : List Nat := eval% seedRows 128 0 v62 []
def v63 : Nat := 0x101e48ba797001f9df7034dcde70739f0af05019880af0801ae8fb70114cfbf39eea301bfc3b2f806b68b02d604d6ac01a7a9e601ada084040397bbff0397ba018df4899501859dd7050483c70401af0287b515c55ba48b00570616d1870dee8c02898a890274f48740bca50bec5bfd012095ff019bbada9301f0f80015faff0308e6fcff0110919a970204c18aff0294da9a0903bfff0e01b6c0af0617d70103e7ff010285ff0011fa97060f0bed48d6ca63ddca0901bff70206849f018bc09d0673ffff0401fc870741fff70507fd870c82d32e80ad0239fdc701ebfa9138ec80c9026bdf1f94a002c988830301bdcc8713da88da1893dd0305f0a6ff2ef8d0014e88ef01bbeef53fd6d21f96b3b9003fe88a971f85bfd702a5ab8d0b0695df0412b1c7030bf70502e4bed70202ebaf0708faf7063ffb87339180003fc7ff03f4843bfed40134e0c3bf12b09e2bceed030ca0bf0182a0f614e7be0901d8e1f701b9f0b580010ab3bf007da5d701d0ae01a289e50301a1bda7018bacd8b8259b007703ee8a07efec0ae615c603e7d9a03a85e204ffb201a1e2cd00019bcc8cbf02e3818815fc8480042f0105ff8731a7f301039bd7000387970814bf050aeabf5c96031884ff05079dff018c84940002dbef42dc836e998b0f8ae60181c89d0fb7b403d9b90782ab0ca7820302f3f7a3fbff
def q63 : List Nat := eval% seedRows 128 0 v63 []
def v64 : Nat := 0x401df98e70ce7b040c9ce933cac8602c4ec840afcdf48879a1fe4d791029181c10028d2c69743eebfa00202e704beb613a1dd001894f70003ffe701018bffdf0404a701e0a6af0557c710c8d68b0d03e7b763dcd10201bdbbcf44fac52dddc302909d800403b8a9e2c701d2dfa8a816ec54be05dca6229c8304fdde40a1810614c2ff026fbc9709f8ee03b2c37ecaf1018a90bb0727c0bf01ccba9151018fa38b841adbc4b625c7b6c8399c0207b28f0183d2e801b88c02f0b0cd9d249a9b0701a70004a1cf01a5d9a70701f58f0522bf010186b7023c87972597e90337a4a761f5d60156a9b70d4cf0f70cb18103018be701b887d645a18c02e78961cdb4cc0bd7f38014b889e109d4a79e3ee9bfa10504aaef55ce0ca99c08b9c621f0de18bae30a07ec8f5ca38423b5b00e83d8042f83cf21f40cacb80201c4aa8f1402d6e5c71890d3a30396efa616dbb50301aae8f5cf020394ef027ce79f0039dec70901dbece704018ff9ef2eeab00ae388319c8504039da1e8cf05a09d089ec50181b3fd0bcdc010f8d2019b9b980683c329d6000e89cf0287ed000afee701f3b8dd00729fdf608ed1f007b58fe51af197a202f2a904a5ecf93bb5d2c029a39a06018cd3f702f2e501f6d3b1068ae69104d6bafe0110e3809706abacae188ea601a28a9f853ec39b0a039f087bfcdf74e69b0237cebf2fc4f85c8d00038bfd81f7ff
def q64 : List Nat := eval% seedRows 128 0 v64 []
def v65 : Nat := 0x42fffa7010fbfff65a0fd0014d9ef068cc302e6c1a61f848501a0f5a60291fbe103e7f00005f6848f1294a4950103f59f9701d0aabcf503d29796099e89b5ee15a19804d5ee1bd29b79c3ac78e6c940c349f50104a9d701b7f5000acee70573f8dc9702a503c8fd0399c8ec0687fba301e8db19cecae50adbf0b148ffe19905f8c029e0a0072dd8973bbaf158f3e6029ee814b3bb39feba0003fcdf0534ffcf0202e2f6f71bfcf1db0003caa8bf01c39dc9a00188b5c10dc88e0501afa8bde70004e18f02d1f600018dd709b6bb019ab5a7070f03e98edb0933bff70002bac0a7002ff754c7d60cc88303e0c602f8d7d301e0fec49503c4ac01e40607d70cdcda63059ae402ed950307f08f2698f90301959a9712e29d338fe0090bd3ff4d9ba402bb9fb101afcab83ffbe4c80193a7a801e0b0ef8838c78001d0d18b00189f09a1c18b0201d9ddba8f0ae7b401a9f7d2e102d7bc0002e4eb9715dcdd03c6d9d81ab5bb0202e7af03e081ced8001480ef02b5a50302948f5cb5b8019f82db0706c7ef01bae0cd06e7a401f6d9a101d28685b10102bcb5df0003870102a18f01949e0013b6cf0074bf029e6abec3052790df01bcaef215dee206e1d00a01af92970601ffff0712c3ff10bb9901a30222b703dca63290e903b5f5dde4bb
def q65 : List Nat := eval% seedRows 128 0 v65 []
def v66 : Nat := 0x1edea58701f2fc9c8c0c7f0aba8607d2e301a7f3a602f4810201d3958bc71ed40308e0e704e79900049987028601318f0008cd873ce093360b308f07c89d2d87a207c08503e8bfe401a8869d02919c95f50c85a50294c61a013097b704a2f03990ab1222cce704018ab70110a0b70644c8bf0102c3b3b701a6e3b401d6a9ab029184d48e00058ea19f13def106b6d4eba40103cee2bf0014e6c7028afb8d8425de0651b704b2a3c301d7bcb2d502a0bcb313bead0185950284e3a5aa01d3cebb04a1adb6990504b4b70401af0813be870606e702798f02f1e0970c66e6ef0402fffdb71492dd03470b37f6bf78dbdf0231ef87031697ff006d9df702d7fc3493c001069bccef0849b09bff0486d884268db88d01ebedf30303f9f88f029b91c10409e5ccbf1e80ce8b51f99e8a0808e2cf0102d5af1480a1061fffcf03c080a10207ff0afe01e99002808501fffc0683ec0709fbff1cbd8d0155c70201ac870195ac9552da910151a6cf0009f9f701fba6d79a05d7f2d10c01f8858702048296f28f07a5f9020883ff2df486022ff0e716ae1680f601029becb7054a839f37e7cb01a98fd613809e09bb7bdced21bbf0012db2870ae5ae047cbbd6a70fe7e0d0118e93023ea58f36b6d5912db4d8e11df2cced0e0ec6d70af8890673af0701de83af0a80cc01aad603c0bb28d902f09d03effbdff8ab
def q66 : List Nat := eval% seedRows 128 0 v66 []
def v67 : Nat := 0x2ab8fd38b000d998762e90e97b30108b9c725a7a002c3a24bd8dc7588880182f7e55f85a1039682fe5fd188ea03a101e0cf810295c55fdfa6d163afc3fb022ff7df05d822fbcb01a6bab001cad80202f70259ad8f0af802d9e2eea50059f705b4e501a5eccb040182df0412fc870690de02bdf2a90405fd8749baee41cfb07ee5840b87f80153f79701e30190a4678ae575b6a505feca000189a9ebc708d4eb0db3c504c18fb80d9fbdbc010180d694a70801e09faf11c3850de1c00fd0990eb68907fc10e492046b96ff05e9851390e13db3ad01ffac01fbf8dd0001aad70179af0704b1af25978b0316d7129fe42eb0d52efcb60301e2dff751a3870901e58097029bd9e69a02bcd2fc4ba7c80001afefa702c3b81da0cb01d59ae8a9061fe70208e09f04bff61e1fe600408f04b1e0b60205ffbf000c8097068d01aaf6c31281c70579ff0408d0870508afdf2dffa56e818d0abfe502fffd0316bfef3c92cc0223ed8f0580d00299809afc01aed602e9a253f1bb01ac8eb502ae8ddc059afb0cd38c05fdf302f9a80403df01c2fec026d0854ed0cfa477c29941fa810002b9eebf46d9da01969eddd804afa39b7be7b6b3020d9fff05c989010288ffe701a4d880579bf002819abb028cdff6018ee98b04b5cd96fbbe
def q67 : List Nat := eval% seedRows 128 0 v67 []
def v68 : Nat := 0x4bef205d0e3b6fc01c1fbdb07059ab3ff0702e6eaff0002c393b88706f0f80ce5abe0000586d1d70002c29db69703feac02c8a6c905bdeeb2b604b5a5b60562a58f0d89d406418bff02029994b70198ccd04d818a26bcc986029d9496880609aacf049299d3016be1a708dcb300028dbad0af01bc9a8848c6fd02b0cd9104068087026bf70202a59aff02eaf08b06c3810880ea0028aca702bff7c5805adb8a03aa92029efae507d4fde0a40203ef04c2b3e30591acc802b489a5e303a0ed9801baaf8c1fa815ddd501018ba0ef03039f0902b9cd8487010efef769c2fd03019b9297058cd0da01e4b984bb000bef06b5cd039c8007ca9a06f9bc0481bb0001d3e9af01f0a39e01abd3e101f2f3da02ae87c1ce0503c2bf0101aacf001baaef0209d70501a7b7188b860149c7ff0001abafa710f907a7ea00028eb70eb6e803fed338d4940901e7cb9f3d148fc60501cd870136aaff49d2f90001b485bf4bf6b00120f3e749adba0049fd8f012eeccfaf208ac90110c8b297020fb7c9e70ee1f1d102f8cb981784a3fa15e9d9eb3782a910f69e0037a287369f809566f1d7cc0644970105eb9f038f96043681cf0306ddbf0180889d0359cecf0162ff00029d872ed1b10302c381971bf3f2015ab9db8707ee940cc2c821afec02afb5a3b23a9101e4add6e4088c0197f40280d00fb7ad04dbaeb186d9
def q68 : List Nat := eval% seedRows 128 0 v68 []
def v69 : Nat := 0x192cffe0004fbff04e09d9501ffdd05fe01b3ea9b01b6eaea02bd83a316c9a902b59e85860505e8fb8739b3b58e74f6a70a05c88705170b0299d6e70054a99f01a30209a2ff0cc402cf940c8201b5bd841ed6f30185d9cd0501a5e0af0907ffdf0503ffff030680af0537ff9f17a4dd01e1bfe65ac0e10da4e40ad5a46e85ea036ecfef05859cc570aa90931fd084ae064febdf30b58e0dc3b70217b187a705e0ceee47f382f9077a88fbff0103f89f051de1ff2f9be9090bef0601cac70203f7001ea5df0a3ca4870204ee8c8f020181fdff6ac48ae3199cb502dadde824e1ac0283ffe05fe6dd02eef69001ae999b0302f3a3faa760aef004c8bfa802998880bd33b007b4b50ab58005ea8a2c8d0bcbc101adeff503fcd5fb0397ab8c02eb9a8790050bb097046f178d0cdc86071f8f0608ff030b9497120abff7040ccf0201c5d75eadde000289b3f70bf802a9a1a228df8217ffd10581b518f8bd389e850001cfa08f0befb3004dc58f011bff09108f05ea93011dd3ff05fb904bbeca429db6a330afefe23acd90c101bd9a9bda00119ad70780f90527df0b8cec013bc48740b7fe000df2ccdac702de9af7e57e04e2d1ae001bafa70601eaaf005ae1e703ae86cc019ae8880188c2d7f926bdd01399e4c401ba92a9b802f58a54acaa0219f9e758a1e801e3a2fb15ab5ef3fc05bbaae89288
def q69 : List Nat := eval% seedRows 128 0 v69 []
def v70 : Nat := 0x1928fc50a0298cbd70e8de801f1e801d3ace906ecf986b80297def806018ad3c72bca8803a4f6cbc07fa9b402e4809a01be8bfe29f6f302a18a1bafd10394abbc0191f2b4fa028f91eca3057de8c705e0e487ba0502aff7020ac08f0607c5d70bddb613d1e6019da79c35d6b500429f9f01f284f00101aac1a754e50624c3f744f0bd086b9e8705c8f312bac80adfe501f60401828fc701f9f8da0aaec2088a8905aa8438e1c41cd0d8018dc2fc9235f99190039ca6f40609d7fcaf0ad283b201298cee8712f395e0019aa87aebbea212cec1061fffff0702c8c1b70484f605cdeb108f9d06a8bc13be834bbaac01c0c5fb50999112d58b065f96a72fd1019a8506b7fc0cc5ab0398e08b05039bff0603a6fcef32ccd6e10009a1a0bf02d4bcd4da056cebbf02208f0263ff070bdf870003aeafaf01fce39d019ff5ce57d4fb08029ee2f70006b8a4929f36d603f1d404f5cb018fb5eb02d9bed101a6cc830001e1d7028aea8ae57f8983c30019f6cf0050bf0503d7c68709b1b381001beef701038cf729f09d8506e799e302d18fd0cb040ce39f0806b702f3f9a50008fdd0ef03c4eab9db01fffec80579efa703dd80ce01adcae31bdcbc66c6f21cae9e028b98b00a02fcefac97002ad6a72ba8b601a882d50359fdb70484850702ceced70601b5f9ff05829e82029bedf49b0bb8db0424ff0005d4b71e9eb20685ff9f9f8c
def q70 : List Nat := eval% seedRows 128 0 v70 []
def v71 : Nat := 0x26dfba06f9c40102a0e70006fdd4f70190b281cc50e4e1d200039f45cff38c15d0c7b6018c82c8940c33a6a7060989ff1bb68404e7898d49fdbb2ef9c802039f0a7d8f0756cfaf0cc1b872dce802b9bf8803079fe6d73798869a0ebbe5038ce9ade4039c86bd01a7f9d40308d6dc8f77fd9b02d3fefadb04f6f42daed4048dd79c01b6ac9b0215dcd701a6a8fa06f9f00585ce7aa50103a5ddd702ab99b80c9cc20021e5cf4f97c603c0c6d6eb5b9d930006fcff039501be97fd01f2889804849bfb03f8cbbe01d1d7bc0186fd987fb4f7e402888f9803c180e6fe0f8df0803885ecfd03849aa0a845e2639ca802d1f4838413cefa0491e2aa0206afa3b703b6c0da90048db8e102f60486d4d5905fd39c01a2fd92081cc4bf073791ff58ec8911f79f02d5feec04a7fdfc02e3b6a9f4398dd4b803d4f58306c9b2900004f8ebb7030cc89f1aafe60406daa701dde1d6070eded703b1a0db032bbfef070ff8e70204c7ff1781bd030180c4af022bb79f01b2a8e40443c5d714932be7b70608e2f718f0fb1caf8502f9afb80104ebff000393ff001abfdf0402a3ff0202a48702039393cf3fb1ba0181acfcda06dc88c814bfb91e8fa6eb25e9db8c0447b1d987010191d9aaef06b7a306e19b1fe7fb03a80c24b8df6dbff8013ccff7010184e2a7040ac89f02ecb5f2060191d19702a483699cc406e58491dccc
def q71 : List Nat := eval% seedRows 128 0 v71 []
def v72 : Nat := 0x1b4f7910504f1ff07bb8ed301019394d7091abee74d97b4049af388d0011ae58701ea8ae90604fffb870bbddc840bb78b0cebfdc6ac01eede0412a5af0e968e16adb3769ccc0ba3f88228a78801a0dbe1c002eb90f5eb04ec83930101ef8f1b84dc0108c9c1b703b3b9dea40c91eb1aeb920308f5cf07b0c38c0483a599aa0283ceb003c6c69308bf919bec01b1f6cd0b0180870f0f91af060fdf1ee7f10a30b0bf030290ef0a01af05b64da78507018887ff0105efe897032b81af020185accf57d68a01fc9cb40283d9cd0201a695cfaf004cbad6e724defd0811b7eb9f128dac9303fff501cec0a5ce1196a4d0050582df0007bd870103c09f0502d70609a6d746d58509c7b103e1ffc30f1e808706dc82ff1203a090ff52c2ad00179708fbc802d5ab14819e070acf0da2d32af2b50332d0bf0001fadfef01a79fb813acc50bffeae1cb03ac85010cafff11c58d020dbf2f880ecec6050e94df51fba21beff904e5ecd1059aba0169898f081dfd97052080871ffffe118adb02c5e1f301a89faa0cc4f302ec89c54cedb50197b9e9ee6190e5e917f394e56de0fae203e8ac62e6f8e30b0190870f1f87ff011de8871aadd90631c0870702e1bb8f09e6ab6fd20d8f8e17a0fd0003fdfe8f70bef4060284ddaf3da4eb037fbd8707b0ad0503f087870207cfbba7022f9edf50e1a4042fb0afc703a7c095a60120df8703d998a70e089ed48f12bbb3e1fb2dfbb60aedfe49c6e007b39694edfe
def q72 : List Nat := eval% seedRows 128 0 v72 []
def v73 : Nat := 0x1a4baa005b1d0a58510f3ce0296a8fa0557a9c7077a870011b2970001add0ff0c9ead03bbe2d0050bfc8704058705029788df01c7fcf3012ff5b70302bb98e749b08101fbb79602a5c6a2b102f9b1db05d6beb15bcad948dbbe8401bfd8f9c802048cfaaf31fa8b005384ef018ef2800333aca71dd327caa20001868f970504e18f498c85065baeff0302d3bc8f1880d5057f000bf0970003f70295e08a02dcffa00903d283af0181cdac04b2b0b8e847b58502cd990402edfeaf0403f7f7ff0a019cb8d70196ccf403128ddf079184e10403a6bde4973e82af060680bf03808d16b5cb0007bfc7264bbfdd08988185000dbf970216cc9f02dbffee05f3fc589bd1070f0141feef018480ee04b2b480cd0bf7de0689f53fc309e29901afd0bd5bc3e906cfc8a635ac0008c1ff1af0d53be7ae029dbcdd04c8e38d22b1f9070199e58a8702cba8b028ac26bca43790cc0182ecba0103e9faa748a38f050ac2f70227aad702f3c68eb30dc0cec001aca190b845e112a2aa013dffff0303e188876f949001b3f0fc01c08e8204edfb01fbf101f98803daaaaa288ac2046fb687038cd8ca01f2818246d7bd10a8f6aa049396c5a66c93f002c1c6f40103a6ac908f24e69c29e50110f0ff010fe1ff089efc8404a5a79b04a181caf40214f197039df607fc17eb3fc56b94850180b0e80f1b8c870408d39fa9dfff
def q73 : List Nat := eval% seedRows 128 0 v73 []
def v74 : Nat := 0x3c5c2e028b5a102a3fe060cd8ff0988df820203c70fa0ff88ca098be39804f7d0bdcc04879ac102c3aa9510f2bc040680d9bf026accfd8f0482b4e49223b48a03fcc1c20101a7bf0079af56bec803d2bfc9980ce8bc06bbe10fadab0dc68a07d7d08401028ce6df03a2be6c08ec95f3048d83f5ea368dfee103a2aa13f9fda8014e970acb8e01c5d6c726e2c7092ed6870632ecef1397fe0189d3f802cd87ae6425da000eceaf0021afa772c8de1409d3f70106b7ff0250a3c701e2b4e406018e8097039659e8861ebee437f7fa4fda8802e0b089019fc7f5042d87cf0188d88340c9ca0301f0cfbaff059db08320d08b8d0205cfe697000683cf46a9ce21bdeb0278b8df9f09a982ed01b9cfe5f835859d0502870619e7030ccbaf030cff0606accf0bbcf1038cf50006b1cf2ff3e116bd9c000389c2b709a3c353dde303d0db0108e2a701b09d84056720f1d90201ce999f000288dcb71cdf8b030ffbf705039c87016705c0b28e022599bf01bb8abd01acdcafa004e3f9cbc003c5af9b8a06beb30119aabf18f0d8039ec394048ee9dd7404cef0b7a40ca5a01bfdc40de6840192defa03a1eac97dadce0229d3cf02e4fc8103acacb101b3e8e82dc1fc03c99a0303ceb3f70001c1cbb2ff07c8d5a14bb4cbd4046aa6c1df04afbbde01c29cb19c0309cf19faf50305b4af4cf4e30525adaf04fececc09a3f78a909c
def q74 : List Nat := eval% seedRows 128 0 v74 []
def v75 : Nat := 0x3e9f3f201f6effd6caad7fa04fa8ac39125f210a3d806caf4e203ceb3c904b2b8f8ec47899d0d09ad78fd03a6b6d10dc8b2b013ffb96ff5f304cdcedc05d0f688e80205f70322ea870e988e0290c99b1237ff0606a70616ba8f0a07df0415929724e39179eb910101a6b70101b3cf74098da90437ab8728e08b030fbfff4aa6ff060aaf8fcf007f01aef611f0de7e2c8ea50451fdf705e0ed28df8002b3828b2cff8a0ed1a406018ef0d72ffef102ca88f09b11e0c4d9019afa92a901dfe1c9bc0516ff4bb33bdea560b0840ab281ac0402ade704eccd821bdbfbcf8c05b7a7d0880389e88d000188ecbf03b8efc801b2a38843fde20236dfaf0409d3f3877785cb0187c7cb8a4ee0c4e86da0c1fc4690cc2997e502e9fe9af301b0c4b501cae6c604ed9e23f4d501c2b1d91082e301eaf7b97db78c040ce39723cc94010ba9e790af1e8ac70a0adcfaaf0587b093b402a198ba0199a6c31ab4da8b002a8707d18706058ec5f6b702bed3058d83d20afbeaafdd40b7fd29d607ffd5ac3ef5c106bad7a628db0103d6a701a7fc8e02f7ef9b015cbdf2c704aabae28026d6833401a9a91ed5ab47bfaa0999e1b4248ad93ad3ac05a8bcda0495f7bba20281f8d505ffffe906b2bbec03e8eea51dabd0129fe234bcdc04fbdbe18801dce08d0001fac0ef01fb9ca80bb6940a97d4e4ebcd
def q75 : List Nat := eval% seedRows 128 0 v75 []
def v76 : Nat := 0x204a6ff01808e9b19c7fb039c91f3039fe19a01958a8b92028cb6c5aa0c95c2f966e9e607938f835f919ce007ebf4d20286c5f2db054dacff12d7f704069196a70104ea870187981187d3011c93bf01bedbc00504f9a4870355be8f02d5cdd3428db301d7a8800302958fa70506a6cb9f6583afa10005b799968f076992870105bcf7af06bf84dd10fa9605eedc8d0ae38b0cf6f2bbab01f5e6b303b7f8d105bec8ab66f6b30799859503afedf491036fb6bc9f01eca6e7aa57e39c0812a487014a9c8f0406f5e38704b6dc84018ffde60d8db78b619dabd366c1b1a004bba9b0a006b4d1a101a7bee5079a9cb3b2017ffed701058ca1a71cf6e1059da6bc0b93fb0702a8fca702c8e3a301f9eba604d5b50001af014fddd70683d7faa111c4f88304b7e2c98d020ecb9703088ff70048c487018cd9910114a76f97dd0201c887ff08fff8923cb8800d01c50302fff8973cfea201fffbd404eef6e8ca1af6dfce4a8285a119fef78b0e188287124bafc70705aed0874dfefc1402cdbff202e4c08d0505ff970281b4ed0fddab060dffe704b9ffb40301abf5970db9d5188ba20bf5ec13fec20483fd010f3886a20a9df2cd0102f3e7a7029feea8c203019fd7ff00018498ff0fd8cf820e9c94e018c9faf103879db0c1068bc38701f3eead0925ddff0339c2cf0503bf0413f70601c4a48f0109d0a497000bf7ff0301fa8f0403ff8f0631caff062c92ff019ca18305f289fc11a9a50301cf8eafe73382d301929cd40bf0b6f4ee9a
def q76 : List Nat := eval% seedRows 128 0 v76 []
def v77 : Nat := 0x49f0930101f8efff0201f9df0282f326d510ccb430f2e5039ad3019bc3cb0601a1f29f03cec2c8f303cef1d8eb0dc7fb9b01a5d9aa01c3ec910ae9feb401fce1248608f7d9d16deabccb0eb8918a068ba3faa330afa5040185c8a704e9fced02039f09d4840802c5fc8733b40413d1b1a705a7d4b8910e949903935699f40b8bf3fd02d3ddde41a5c30bbec0d201ddf7980782cec7ad20c41cbba936e0ed01068ee9a708a3b68305e3d6800289c9bb8249839904f2aed7060782ccb0df0008c6ff8f0404d895e700019cbc8cb70005eaae91cf05a7b0edb129f3bc2ac6910bf0f9cc06f5f0b3840597eb1cdb8805d5b4f51bcde1000893b8e4af02850202fa870c8d05fea40891ddda020688e6ff02b4f4fa05d898d954a3ba06d192b2a60352abb703d1b65c90f30202b380970c01a9a8d705c59ca24aeda371b9a10401f5d6f703cbb9d10bea957fb89a63912bd803fc13b0f036dfa1018cf5910184b1d5049fa6880004c7ff05b1c30207edcbaf02cbc1adcd4c87eed5018eecfcea0be7f5fe029887fcac03fc81d8060283fd9f0105fef719d7ed07f7ceca01a9a7e40792e78401bbdaeb1ca0900192e4890dde9ff4ce06cca1fe9438bb8216ea119ea8ab059f8ce68d0501a1a6998f017736a89c03fc9aa1069ec7d00ba5c3b20bafffb2b80720e71ef1f5579bbb0a1186a706d8de28d8a60ac8ce01dbd59d7bdeb80a8e8ff20cfcd59eb6ac
def q77 : List Nat := eval% seedRows 128 0 v77 []
def v78 : Nat := 0x681c4ae10c7dc28c39708c1a3c2dd040189a8a709d1a7e109149cead719dae8c58128db02b18928a886031db6c70b8ee335e1d21889d9e806bcaf0ac5bb81088d99a2d00bf7fe27ffdb33bc8106a6fd9e0acc81c206f0f1edf202845192e106b7fd089387d8c101a8e7a3118ada92b60420870b60e4a70103e18f061bfad701018fafff020ddfd0970201af0201fed7023ec097579def0616e715abf40205aed70705aeef01afabee01028883ff0603f0b0d70102ecffc701ad36beed019ab2c53d81bd0003ece4cd97179ccec40213feb3df0ce7f8ea03a581fee11af6c5a80e1fffff0d06e0828f0409fe87000987000df987087e870e6afeff1c80e202e49c860605dbe29f0706a0d1c709a0b90e848501a6d46ae2b9025bf0a71dfef303ae93fb07c9a984f51aaa9ef305109f80dcaf32d6e701ac05fedc030eebaf0af5c33b900ed3c131f1f40703979ed709c88c9107c4fd03f3fd0110e9df5a849201b88db827848a07f48ab206cbd6b302aed39cf501c2a2a2bb4ddcc97fcc8a3e858cf1449deeea0187b7999a01c595a488042ec0870413c7af090199f7d70e52c0870605bba0ef06b49b37c9be1ed5991e80935dffdb0298e4950b919104ad9bdb053a808f01ff827e080191bd870003c38fff02ddb5bb2bfbe106c7aa07fdb6ca7f84865fdd90840006dfa3cd8f0fa7f0de024596af7e0001a1d88f24f585c6a103c386a90ee6ac91eeeb
def q78 : List Nat := eval% seedRows 128 0 v78 []
def v79 : Nat := 0x488b5da02a8dd8a6b9aa902d997e00ae6a88d820003808730a9f50321c6e724c25c8aa624aabd33838404cca1b112b296005bfaef08ff92de18cc8e060889a3ff10b29b5395aa02d4e102b4ffd84ab4029faef202fcd2ca01d6888b17fbd04a8b8502f596d1c813f5ac86019ce78ba801d0c2f2dc02f7bd8da8020dacdf0409c2c387032afeb702de03b4cbf043bc81000290f497099085028dedde5bc09d040582be870204ef970103ff2fd3010685a7030eb6970286efea047ea70280a1dc0f9aa69108e3ea9db101fffbfe0205d5daf7060189acb70b8ab9a9050ddddac70501a2f3c70006ccf7d0af058ac5040da08f10d88435025f1099bb01fffee30fdc80b50407ffaf1bffcb1280fb1e81bc09efe10021fdbf67fedc21feab03fa84a20ba0f90397fefe0697d78dea0002cd84f3d703ffbd02148287010cecef6a81bd23ba6fefa50feefd9147bafc2cd2db0008b3c4f707ffe8840002b2c6a7df07ecf9960788a2a11491d7cd04b6bca5e2000491d8fbe70a019e9bf7010cd4f1af58b08929a6c24b9b9e0344b78f06baf908c9e8a9029ebfeb01a7fc8904f782f103eff9db20e6ae810d91b19a000898c5c3ef0043f3cf06d1b4da17a309f1ffeb06c390daf225d5920201848f0422b4b7051fbfd725dd029fd9fa148091a402e8bbab08c1f083db44f2b9229dc303b8b7c3010186dccf0409b9cc970511a6aab7ffef
def q79 : List Nat := eval% seedRows 128 0 v79 []
def v80 : Nat := 0x381cfd132ebf508b28eab03dc16f2e7ec1ed0c9b19c07a5c5a00890cba58501d2a595e201aed7810308a595df02ceb7b503029aff020581e5b7046289af0203c3d1ef09e2c895d007fdfce30416f4970101c0f1bf0110b38c970794a2e2dc2da21ad3db0bfc9116d0f12398910896e8dc0b91e0a5209fa105d00993a48e07e58ce009aeddf8920326d39f0014ef021390870303a2bf015da5d719a4bd29e5030590d70cf35ab8cc043fb887000587a0e70292ebb44da5d312d6f80ffff137a8f201aba6a90116c3e702ecd40703c28087040381a98f37ff98034cd6a7000784df23bde9060ceeef0003a981f706cac9e970bc9a3b9681039bf506b7fc6385e30d9ce20284f09b6fe9c801d0bcdf830292b6aba155af928a020e8eceff05d0f88901cb8e8e820399c6b1fd012cbf0525fcff1395bb0394eb5cd2d4010cfff7059394be0002c9ceaf020f239cfe06c9daf203f1aa851ff8ce21c7f506add5020f81ef0470fc8f0a86ee8b398ff533aab005c0c5f52fa8c602d881f5cc14e7b918ace1ec10b8a8fad801a0f91ab5c907b5eac00abe80e3099b99a5d818f2a436e2e40399a7032491b702adcfe508fbdfc33dfffd02e4e1e402fb9d024fd3870e9cf4e261e3891788e203bff6c00dee9502e4a383db01deae86a201c4b4e082038491bde9030f26a9cd02d3a3e10502ff109e20a4bb12c882f9988c
def q80 : List Nat := eval% seedRows 128 0 v80 []
def v81 : Nat := 0x1992f516e8e0cb031fe3bf0402fa8706018cefff0294e6840592e89303adffcaa302b282b90108f48bef0187f692030bdaf19ed70db6fd8307e692d818b0b5a408ccbface246f5932eefe510e1ec8203de9491099ffd8403f5b6f10aae8bd97dc1ba0ba1edc08431bf9304038caf0023df38b787042dcfff01ce88fd0329b2b705b6ce5efc59b8852be0850468e08708ecf2960344ce9f02da09a5a6e201bdc7a83d8de50401ffe729c1c906bddc79fff80b9eab01f49de101048385af018bbe8e01d5baf162889003d09cfff32ce2bc8201bed08201a9c7ccc32fb2caea1dbfdc05d5b8e8fb5f94920902fec7010ab70627df01a89faa1cd78b9404e7928c37b6f9e6e95cf78e0b8088959309cb0702f79f000cae85f7058585afa50bdf9fc016e8898a03bed2979801fce7b3a102dde9a905ff8ad803f7ecf203949b9e02b6d6fd6bd88c0426a5ff16d1ef868c0d01af0e40c0870cf8810416abbdaf09c0acab019fd1865fe2c914c9c2ae000aaa96c1b701019ed4af0413e1ec8753c9ee0403ff022ab1af0301af0a8891d4de0016829ac2870402ac870101af004df5af051197c3c70381c1c40209c082af29d28d07d4f2d80605aee7d70a88f2cfd40022838f021680d701a9ab4ed68c13ef94fa50d4d908bbc88a910bd095ad011dcac72cbc021fcb97089aece15fe7c90ba080a25fe6dc06ec8002a3f309fd9af5e50a14afb6c7e7ff
def q81 : List Nat := eval% seedRows 128 0 v81 []
def v82 : Nat := 0x10feda4d70208f58bdf19e193fec202fafc02d905cc88039324e9e2058b0011fe875ca0f10b8ca9ab0a9af5812ae0e9023c9c8f6dd6c50db6ccd00cdcd906b8dce0c405dfa1dfd10d348a8747f5f00e93db8c0160c78f0112c5b69f01e68bc8039b92ca4b8dd90d93a3e218b7d6cb0bedd8c4cc3fc18a29edea0202afb69f08b8958603a7a4850eb4c7df880102c9c8f705b6c7920501ca97df0dd9edc80203b7a9df05d5c6ec0204b3bcc75feb0302aa9773d9099c958800608adf080bf2dbc48f01cef0a20690f50188ec8d0c088881af20a60aca9eb90602a3ff051dbcaf0c95eb0504de98e7128f8ed002ebf3c1003cb4f70708eee0908f20a1a51092dc032f8f05019191af04cac2f40ac9a3082c80c701a987b810cee29870e790050789d7c70303d6cbff23b58909dea3aaf217d3f48b004893ff01b0a9eef90b2989ee970cb08f980577fff7051fffff0408e5dcff01baa7880c7489eb0301a6d704b1d9022aa7af0007f709d5fab903ec815bbfb101becfe1013bff8f0420d7044fdebf15fddc5a8085070691c28f0103cfebc74ad3e113ed8b0027fbdf0bf50197f1ad02809bf10239decf006c9ca71a80931099c99d03c8cea3e27db899940001afeaff0ff3f44086a58a1eb9fc900131a7a701adfbdb0290fbdb0ed7bd800405aee3af0289c8f5e303fef09ea60817e4cf16c3b7046897bf080fa3d70206a9d70017e7fcf5c5cf
def q82 : List Nat := eval% seedRows 128 0 v82 []
def v83 : Nat := 0xdd9958fb319821acaa6b01096fb988d019ea6d5018eece648fcf22e92f002ee8502cb8df5000cc9fe9761fecc0adf959309cccb018fe09404cf848e04bed69905e3d99c0da6818aa206b0d80102d1df0506edcfdf02018fdbaf080cedd0cf0384fd041fe701d1dfa9071bafd70049eacf588f9819948e02a2e9ec2dabc00192aad405e4b2eb050295f9d707e102ee219ec077bfc008c3e9880204a6c0bf78f2be2bd1810104aba49e970195c7e4d153e3f3b002c892d7c304c9ab0004c6ca8def01dfc0f602f5e80701d3a99f0eeda7019ae6f30007af88871e95bb0c8e55dcd30b91ffda010bc70107ec9709018ca9ff03aaabe3039caf20899102dacede048ba3e50101ffff11d493e907ffec1bb1f5eceb08dbd19c04adf7821b88d2b60b97a1a7e201e1ebffba36d6f207a9aed00003c5b69f0ceaa4c136dfa111c197bb08dbfcbcf304a2f48dfb778811d19d8016f5d899810db08c010b8703ead40433c7084d85f7001592d71dfda50402ebc08f0301cfcdbf0aa3cec602e49405d09105a9fffd0301af05d5bac601f20be7cdc50392b4ba16f2c90386dd4cf88a05c1dca502a3c1a8e405ceedf903ebc6cedb0201f489e7bf2aa7bdf2048e8a9ad10521e2a745899d070b9ae1870395ce23bab90988da01f6894eb8fd02fbf98c0b8eb9f9012ab38f50f989019fce870281fd088ff2059cf990018cc38a03a7af82040188a8ef02a0affd090ccfd9a2e70002ad9dc7040181870119c687fdfdff
def q83 : List Nat := eval% seedRows 128 0 v83 []
def v84 : Nat := 0x1dfb2b90ac6d5ea39b9c207b4eabfc12ebcfbc201019ecbcf0101f8ebff1bedc8e102abbb9c02b4e4848b04cbee948802cce9851139efff040fc3a99f3ad4f24080b002eab5c90ad7cb8947fef219eeaf0577fe973c81f40c01ff870a01f2bb871894cb0507f5cc8f03fddbc1229dbb64839a0ffb8a03fefa0fb2dd019bfff810a8d9d85ca99d080ba2a8ef1191da8201aef59b41878c1cff832dc3e49a0191de8fc90d9fc092a50101fedaaf1d8186db138dd2910349dcced9b70180a5a10197f7da11a9baf902da04d4f102d6f82babc40202a3f759be82077d8ee71fb59dc506f1c483ca0dd2829912b2cea807afb8d801de8024c08fa00bfbcb880001ea8b94a704e99da39a7e9582509d830211fffde701f1add601fafa982cecbb030196ef01dda8f901c0c28b07e981001092bf0d81b90268bfdf038f8ecb05019b8eef07bce69a03f6ab799de90402d2d8ff19e395d90491a9b001f7dafcb30c968989f20190f7d000778f118581a80207b3addf0015acef970ada84d8ca018c828310c281fd05d694b818efe70001eefbf704d0c1ea14eab8900feac51080c801efc8800501fff5a70e86badc8504128bbf09e5830306870539bbff01efedf208c4a28a02d3bead03a9d0d901ad8ad104c9e2a802a3a58d04cd8da10003972ff0c009d48502a111b0e2c105fecec3128bc5e8d97a9b901881f28a23cd8ea41d8bff900dcfe8e1bc0ad0ed849a1c888da8b88a
def q84 : List Nat := eval% seedRows 128 0 v84 []
def v85 : Nat := 0x31efef9df10ecdbdb880194b6ba0702a7029fbd0002d8b5cf10a2eba401e0c2dd010d94ed8c8f00128f0193869a01a7ed0243c0ff00178f3fb6b402a8b1d5021fbffdff3dffdb03fdb9800684f8e104cf84c316e9951184f8ecfd01cea2f108c6f7c2018ab501da9bd30305a5bc970014bdf4a70895bcf9010fdc90a701879877b1d50110f1d488870101de8fff34c2be01879a0dfdcfe0059caed60e8680d41183b3bb0ee6abfd33b0a398aa42dacb488fca14e8f4a00787eaad0119b085b71184dbea1099f68ca001889f9922f4b3d10dd1f9c8e10fdeda96019bf78d0010a0f2f7d705c785b00cd6d3c11097c2b221fac3f686053cc1af0b42df092596e70301a3eecf0183dd0007fef9ff01a9fce7021695f98f0181b285053fccff000ed380ff118cbe8b07bebfc38a0e82b99f0c01c09eff41a8a91e90b7dc10fe9f8c0010f9dd9f031eb8a1df4ea2940e2fdcff60d7820df6ccc412b7d4ba01ddb2ab910240d5d7319eb8b304bab2a9d835f588a80c57fff7070db4809f2c83b63fc5027fbcc73ffff301e57dfb0d5f808d3ffed80d80829d0b21feff057e80870c5ffd87060de1e48723abe20cd3c6018e83a61ad0e525c7ea03dbeed101dbf2bb0b1fe0df2080d90899e3c309a284980fbe8bb6f2031dd9858f0501fdfc8703209ee2bda77ec6db023efdb70103e2c7730101eea0a707df8b03fffffb70fed3020392bebf14a8bfb001dcfda20cf0d8bb05e9fb01dcb01f9ea29dcda9
def q85 : List Nat := eval% seedRows 128 0 v85 []
def v86 : Nat := 0x1590df07ddf977ef8910d5b6b90dc396c203f212bbc0feb120bcee0211b2ff02a144d39a28f4f9001ac2df15aaff7d022de2a76cdcdd0207b6eb970eb2afb906c696c446f98a56f2f31b8ab9b805d289ccaa02e38791e8238094c503c099a1f80688a693b24fc7d902fca8eb0b87d59801cdfba90006e3e702dff215d489e4db18a5ba08d99ea30101bda4e710cbbf0501a088970401868ac705cfc7980dca969a0602a69fff0ed59ec64ae7c005b0deaa0c83b7d301ebe7c901f1f0cd08c9f5eae3071fa4a59f05d1f9e3239ce2e30226abf49f23f5ce8907fcddbfc913f1a4e90b6dc0870501c0e0e7003f9cf70b11b2e58f079afac20001bbab9f16d99503bdff980d0698dae73ea4060bbbb09f0103e70002948f2dbff501c481b904f0b3f41fdbd2de11c7eb8cf10003b5a7af0b0c808087010fe080870c02a1d8872fe6ebb50d03f38fa724d4e4109087da1083ac9a0d99d3909a05488687077ff9f76294d321d7ebb625b6fb2fffa10482b437fcdb2282a10232c74ccda412fefe67fed82fd6d301a9fa8933fff80dfe86f411c9cc81aa71b8ab010880870101e7cff72e91d10aac023bd70103edd8c701bbb7e608c0c8a10213d4808f01cab48205fff3b604fddabad01af011b78ed8000eadcfb70ff280b808ecd0e9c101a8a0bb9a0793ce93922ed3b50184a3be0fc0c5e531dcd849800db8b8f0528ef30188ee960ca68c0fd28da01381c7e10004ffa8f723acedfe888a
def q86 : List Nat := eval% seedRows 128 0 v86 []
def v87 : Nat := 0x1fb2b90427f9d8870224d6bf0017a8d768d58d023ffeff0113b0ed8f0210aad702d5a002b1e09113faeb91d92c83b5c4f20281dfe46e88f7011dfe9df709908bc101effca103adf9a802aacfa7fd29fffed811e7a8e3932fffd126d68415ffa90003c1fdb71eb1d2b20106d4869f01a2a9b902d7f9f810f3d5bee2011af4876783b5071780a0cf09dc8b2d839c48ff8010b5d9c801c3d6c316bbf98a01db88f21480e1d7d91add8e06ac83ae11d8dbe40610c198973da894cfe824b693c013d2d0d9c023af9114e7cb15dce78b0205adaf0101f2a3ff0113cc99bd9f0fc1a4c00394eb000eccddb6e70062a70001e0fccf02d80bfea1fa1ab2a7e56840edd91283f9000ae70cf4ee12dacbd901f4e9fb0593e2b309c98bd912c0a6fdf103c086d018d9dc8e01308f036bd0bf3a9fb80741c88f004ef7010980af01d6a8c903eb80a573efd50ab494ac0ff101c195a81fffe404c3f6a971b1d82c99830691838a02e18cea039fa2be019af3c03ffcc2037fc9df01a7bb8808d89d8039f7a001a89f8004ebd4f406ebc39353e8b90188bacb03de8fdda10403e6a3fca73dc284b928cabbf1044bb7dbff01e8a7a213b4e002c6a9fb0b9dd3892f8092d409b0e997e02fb5d90203f70732ada7019e8bcc0d87fe03f2ef8d0613dc870ddcbf0180fc8e16c69dfa000d96c3b772fc900134d3af0ba4a0000cdb9f40a9941cd4ba9a0305cff1870205a193f9c728a293d812f6d49f8825f79a83a6b9
def q87 : List Nat := eval% seedRows 128 0 v87 []
def v88 : Nat := 0x902dfebdf1f94a42cd3808504c5dff903acaaefd0039db0c1030de8a2ff15f6dcaa02c0d20bf8dec0940602bdeb9754f6010ab7ff0301bacf04bdb60007fa838f24c791840101beffc7003fbbc7000fb5870621d88710beec8e06dacbefd8228d8b0695d9a002fc8ad311ba89d8248ada051ba8e5df179dbd8ea910fe95db1586ddb2528ef111c8ca81f802a18c9801ffab0595aca608b1ceb11c939f910bc6d229fa81d42daab216c9ced39a7d96018ac0fe01fa07de8c30df8e010298ef4a9e379cfc0924809702f1ffd6036c80bf026cbfd71efffc0015a8bde7128e82c13bff897cbffa0bbdfc5bfec857fed101cbdde901e8dc8009f08a900295bd9001e0a8eb038d978001bec0c963fdd54ffe93038ff6d003a28cfb07f0da919002e7fe039b8b8902ea85cab907c3ce88f004afebf3da21ce9065a6b83885bd21a4800359a28f0af2b7fc3bacd69509d6988a6ecc81b4d103e1ede90ecaa08c028cfeab01daf6ec15dbc6fca30003ebdfe701208bc2c70295ffa001c9efc40a1cfadf0521d1a700028aba8f03b9a4981affc7e309baefda01e4f8f001ceabb817b4d4ca08c4cc82e10197addcfa0bbad990e1679801a6b2802bf6ea02cfbddb0ebdf6b909cb04d6d2a803989ddb019a9037ac9b0101e7b5ff05c0efbe0303eef4ef01c8a6900398832dd08b92cb18bae3178e858e14fd9bfcad0a01af0dd2b7042ad4fffffdaf
def q88 : List Nat := eval% seedRows 128 0 v88 []
def v89 : Nat := 0x1978cc432eab8ca20cd9eaa0899adb79b12c2ed08019ac08709b48f0801fffcdf3ed7bb0516c5c4970220b0ff01e0aca45ccee90104aceaff076e88e7089e8de90883d1ec01f9bdb80101ccbba70433bfff0503f8988f0004a08740a79d168bdb940003b789bf0403afc8c09f0115ddadf1ef0212bc93af04dabbfe0303b8dfff07bfff8b1291dc8434d29c15cf81e611c89ffa33caa9d3852a01879b12a0ea0bc5cbb913dccd930c84f2fc2087f48110c39bcdbb07eba287f00a55a29f0002b1ef07aee50c8ffe01ac8fee16e9979005ead8900273eef70401c18e97050e9897af038f85be01ddad921dffc19d1782b49432cc94e318998db203a5a5fdd102e4c0b9a911bbe7eec50395ca5cced90067030ee096e7068d9eb81cefe1ab8960e1ae1ab2c18910cdbca00709edb6a70dc6ccc405e9f4f301a9de4999cb14bef8e201228bdf17e4d5e0de0049fbd704e4e5ee0ac097d205cfe0ad01159be7f744b78a011292c19d970002a2ace75f938a08dd8092012682918f02fe01108cbf0aa68fa501b8f6c600028f9bd709b3ba9002aeb1b11497dee2910202dfa48f2d9fc8b80282f4e48146e3e28322a7c18d075fff87062ffeaf08088fdf0601e7f087050f066bff085f93f70814a0869f3d01f2cdbe01edab9a05d480f00402d8d3970285bae809edf78a0401fff9ff0410858f057ff9d7028ffc8b030dedbe870006b29ae701cca4a10293d0e402e0b8c90105a8b9c71ed2d6e02ffe9889dfb8
def q89 : List Nat := eval% seedRows 128 0 v89 []
def v90 : Nat := 0x79ac0dd7ea100487efa00389b3a8039a8bb105defab30effe18d12accf0303dbb6ee9f002ff899e718b487ed95609c901591fcee03ede3b84da101d1d5e90301fff8cf01bb829008c6ff8d0bd8a3f90402a1d48f0015db91e88f4da39426d6b943d8f10298eb80029f829d1e93dca44d9fa2006fc4f7030ac680870bbffcdb01948eb82da394d904a1d7f96ab8890317d7e68a9704b5fafe8d19ceed09d3029fd4b6013aa4a3f71ea4dde808a3c7a7e11ca8e8f2a10ec3ff8931bfd4e8cc0198ded211909217af9ab414b598ba3f9be0c012879d001ac9e2adf753aaece51ff8c0f920b5a2abc20df0c381029ca9f10694d3209995b102a2d14eac9006d3ed0401bbc59f20b3d9cb05fdc7e01ad7dbc9b824c2a502d6988201dfca11e1ea9415f582a111fbc305a29ead03adb08b09039bf08f08bc89d00ab9a6a000029fe08702aea2a511c51783dbbc0686cdf2043ffeff0008a7abb78f027ea29f01ffcae602a0dcc2aa38fe91dd01a283aba90ea3fbfb83020481a5e7249bb803afcdd10dd1c3830424bbb18f1ff5ff01fdc08c22d4c38804c78cb016b59b03e8dac336e3dfdb9811bdeab31ab1eec7f104cf8b902985e4a20001dfc4ff3794890931e2c704eed4b2109fc09a03438ea708ebed9811f4cde28008ad82c9c801d4928b2dedd8eea20522cbdf41ed0da9a70002ddb70196fb9019fcb10401fd9acf098baeaa13a1b6894654dfbf000ad9b0cf02a7bab5010896f2e712fda6ae05c09ae013efc4b00dcac5b9f033d6e793c4be
def q90 : List Nat := eval% seedRows 128 0 v90 []
def v91 : Nat := 0x11def55ffa8ca2469aa8b802fc81851ffc843ffff90bb0e78802f98a0812eca1ff06028f01dd978d083ffcf7053fff970401f70211f9ef034e809f031b9fc9bf05feca1bffca3e91a124ac9905dde49f047bc2bf61f407f87f93f803fe0180b58c023fc2e73bc0c29a1ee08088fa1201bebc8f1103ff063ec0fc8f04dbace31abc8f0503bcbc87218af701fc831fddfc8e409ce492d40007daa701b3da8048ca910af28703d7a603b0db77f3c36d02048f01ae0b7bf99f0004c0cf0dc6c6c201f1ef8c23d5ee8129d3b915b6d503ffffe8030584c4df0fb7dc8d0e81a7a807fba8b80f87a9b00302a3c88f01dcaff30fc58eb39225bb81e20586e7f5fc0995d38c911499870a02888087040180a77be1c10703e70976fc870b39fff70236fc97070b83f7040883bf8f0213e0b7ff01a88b8b0ad2d801de88b30707a0b73e80b81b888394027bfc9747fef2013c80873ec8c50303b5fde725cdcd43f29f00199087af0377fc8f018ffcd2348d8201bbedb222f4f7f101c98df13ec7a5ad199fe08203dff4e03bfcc48101e792888b3ff1adc058f3caa419e589c8a81388a10608faff0001e596870bdcab7a8a3bd2f1800193f5ee97f50cbcaeb502daa7ba33f3c101d28da901ae020ef49709b8eab0e90cf004eb818cba05f1f1011b8b92af12fbb133c6aee04982b7813cc6afab02f3cbd9b024c2996fa1ffc342c392b00908dee2b0e7369dea2ce3ee8106e8cec205d783e10004e7c2a70ca2e0b03adde3d7c4e8
def q91 : List Nat := eval% seedRows 128 0 v91 []
def v92 : Nat := 0x6d38bfe25f5d49119c9a4f8061ab7c0a7bf01ffffbb68809d019bfd06860245dede8762ab2799d569848e025efdd702cff98812b4c6980aefc3851897d2ea800afca9a2952ca0b135afa90b10f887004e9fff2fd7fa0017e08f0395fee80b99cccc0239ffc4ef688de510d4dd0bc1a1f50ddc98a809f7cd9bf10de7d2da04c9f098079684b80002f71df485e922eeadd08c22a68be81c9c95a0528ef633c0a30022e98aff4be8e108d2e5c018f3e5f30cdeb5c44a8d9cd302f086ceed39e49f800b89d8e51ebc9d88c9020996a7d7158efc88029fb48b031a938188ff01bb9fa90004adffbf54e08a01ddd0a000018b8fdf3cbd93980bb9daa222a0a4aeba000fe3d8b7014dcc8f01d2dab627dfd8a40119f7b5df03b7b1c8011dc8928f0fe9e2c021d694f1c80103ff01a6dd0268f4cf1f8ab20201cd81b71dc9d6b30abed2c80bec9602e0b3f30354daff041cb1c7ef21b0fda166fff5a08006beb901879a01fcd6a236ccd325c8a58d0dbae303829ca638d0c99509a3c5add117bb90f4c00401cdf9cf27e681921bc38e80891d9c9f8502cac2c036dfa51ce896a6e80499a48fb243f9cc8b9c38cdab0403ff34b7c9080180fc97040187ff0aa6cd0b3fb9a702db0addae0134ded70284919a088efdee04088fef872c9c829e01d0a2b10406cf09f99403aab8a5044bfeef01acd8d9000280a6cf0012febe8f09a0c7b210a1cbec010ab1a986cf04ddd3acb30204948eff1cf0aff83fafbef823cef0c8429ef7a33cbbb1a003c1b694fa4094f7d9a49a
def q92 : List Nat := eval% seedRows 128 0 v92 []
def v93 : Nat := 0x380978b0a97bcf80d92f49a048582f009949ec3058185c85ac0fa2884ae9a1b8eb4890c88f1808602ec8ce7a03cdf88e3019387e9e90165998dbf2ee6ebd14be0afb91394baa0a1050181c70163e4f702b5db950501c9999f1f9de9f51bbd80f510ded0c101a6ffc914d3affc1688fceb14a5ad0601fdfc87019ae48217ccc2f80acdc58d9112e6c1b902c0df8261c0812dff8cb84293f8cbd83cb197fa068eaae34eace1f024a3aad8f901bffd8901abdc95000297bfdf0228dac0a77aa88301dbfe60c78901daedf102a1d5980adfdaf2020198888f0348b58f56f2f12fefcaa3198df2e808efd5fa0bd2d087c204d7ab99b370dba4fa04fdf6994896dbf812bdecb9ba0192f3f81689f1e109a383c50001b5feef0ac3a5d8010192a5ff019984965ff093f12ac0daf3e801d886eb01e4adc50109b5d6cf0482e59601b7f294010192e19f02c9c8c524eeda8956d6ec3297ac238a8d04989df60cfda6d60191e181010ec5919f56cec1040cff8a9f1bdffd8802a0a08a010bd5d0e4e705be80fecc019791824ab1aaba4893a8f902eeadb02bba9744b7ecf306c8a6e869cba0bd0fd4eabcb90429adb7af039ac49911a9bd3b08bac3020aac80bf02f995d90495a805c592e402a4bea90502ff9ae70002a3ff0623e4af020481dfff04ebb7fa0016d2889f0106ebef0ec2c811b5812ecac409f2f402039702e6d803e5edb63191d08613a7dbf80204f1cdaf01ad9eee0403f7238ca0aea8000cd5c2bf13b2bbae018db0b603ce83cd0148b6b6b9988f
def q93 : List Nat := eval% seedRows 128 0 v93 []
def v94 : Nat := 0x10a80af0377ffdf03cbffde04f79fb027a0b83df5928c10e6aec00189c18101e9bdf91cfaed45a1db049c80820005fd8715aac30605b8b18f1efffc03a2bf980588a50f909a8d05ae838009d7fbf977fd9e04ebf4b10cea848802a9fbb015c380b2ca09e1c5dec00dffb9be89017bfff736d08d31bba90cdae38602e5978d01dea0b7cd980190b9a4f82baaa3ffe817c0f502029deeb729c6b70cbea6b31a87df8213ecac80a15c9fe9e20ab7c9a308b3b5f38905debdfa0e8aece3b904aed1e9019dda8027ecf3d102a2cd9113f6eff344910397b4a15bfbf9055aca9ba3ef0755a4d1af0001abfad727fe888d02abf7fe0385a08129facee49103c9f3d50d018483ff0901a6cfff0002fffdb70101a9af16d6c60153bcd4ef0001aad3ff24d68a8b018afbe61fd0a958acf4018081d58390010b8caf0102d7b3d7013ff7af8707fdb1e02fcfadc102e392178ec8a9071ecdef0201c484cf06d6a3f8cc2281d0858407fffd01a6db0196d68a0183fdfb2482ec0295a6c44deb80cb30ba86bc21c0a9dad00b2ee9b7e70204c3b8b73ffff81cd4d8a00ed4c502fba0d32f98dfd801a1fa890bb3c927f4e9b2f810dd9dfd2bead5e002a1b4a9019b8df07acd8d9bf0298a8ec7e909eb9ab00006ad9de8872093a68ac52285c4a8000e8eff05b7e1a11d9590d99902019ac70502a6c2df59fec9069dc3aa13c79ce802d0ed22bde08d03fd09d2f7f907adbd992ca48317fa02af96f13cf3e88221abe5b7a803b3e888f160b5eff033c39e0102fffcdf0250dad70214cc974d9ff680b2dc
def q94 : List Nat := eval% seedRows 128 0 v94 []
def v95 : Nat := 0x1039f0141f1c4ef20b7cef56784e7e1be038f8c8001d3f7d0005281c1ff0ac980ea31929091e302ddc2b83085abaa0b9a8aee60c78c0173eef7011fc2d6e70107ec87d730a4808009d4f0d92fdcc8fd0294d3a007d9a896c1069cf0c905c9f3b5e00322f8f4d7870707fdfc9f2582b0e8319cf9099be3840292d8800395c4885fe6c0fe38fbe881800313a185e736f9edca11c7dae229899cb624f7ebc9015fe6df0004eab39f022ff7f991f725d9ddd0027effdf0124a4e2e0af37aae4032f077df3cf03c5868d041aa75ddce18d0194e00001a08ba720a0861edc14d487b6039ae5ea2790edb1ec1ffffe07bdbf898b35e6f8800278ffff0103c0a08f0717e08f0201c7ffdf003fffff27e091e67feef241c8cb16d7e1b10482a3d913e4b2880260808f0201bf6ebeeb0565fbb702fa8085050180818700019ff6870203bfffcf15e18dcb000680aeff09fed08a00059ff7049ad9a11faea155b184ca000ef6b1d3871de18a0504bf87eff701e2f7d48a03bfaba93d81b0e0228fe9f66aacd4d007b0c3c7b9029ec0840fff9ffe810205f68f0119e6873fc0850020dfff03bbc1cb0517eabf0384fc10858d8d2eaaff4986829501fff4018cf48303fff3fc022cd6873eb69d1fe080820db5a0ec890ca5bfea24e889dd04cc96a8017bfff726a5cdcb06f28b99eb27faa58f941ea8a910a9f3fc23aef4aee10189e1d7d62db39bd78b0202a692f70265ed9f0401d7018eae025cfff9e4ffff
def q95 : List Nat := eval% seedRows 128 0 v95 []
def v96 : Nat := 0x1eaf49c883690c19fe02abeeadca904d5e9ce02c6968a0006cbe5c738b4a3dee0108fe201dcea9010e8ff950140eac4daa71be0ead1058cbb0104b2e1ef03e098b43ebcd8c5000595beff6d95dc98358b97cae008c8b8f41999aba108ecdeab01fcd32ff7b28906d8888b0741e8f70179948f000490f78f35c6ef011fffff014cedcf3392a80ca1c08c021d88898f05aa87bc0d019589852caed2bc0fac958018cab9ddb40301b1da81df1b9c9cec88000f02c0bffd0c03dfc48700069eb9ff46e1c2940701bf0102a2bf0a1dbc8f02729e870905d38a8f000bb5af970023fed70ae6bab002adadc85494b1fe6dfca1d3a034d0d7e8bd03bfcff105dec8038ceaaa1bf89de20329bc8f3dd6bfe601d1ed9470cc8b58919d25e2b8f91ed7a5f4348bb7be897684d10cecb2a90ddaf55bffd1dc9546e48602058ab4ff000485dcb7028ed5f005dfcaa107c5ca9c26baf49a037aa6ef46e7a913eee7b50402b7afd713fbedb4188ee30dd8a305a2ab23a2978a2ee589d918d4ff86b40006ced5c70063f58ea730c7e1ba01de8bd00001a583eaf70592a1e4a065a4a68101cebdd03ec9d8b1018c9eede00fda8982b40cdaa57cc3a0359ab11186ee02e3f19866fffa039bffe30adeb88b041d9f94af038df7fa01cbfcea03ccbb910309fab1bf1394dad203e484a113eaa7dd39c9ec8a07a8ce8006a4cebdc02bb9c79be10306cea3ef021b84bbc70ead9dc6000fe08087040694dc871ce483016697f3dcffff
def q96 : List Nat := eval% seedRows 128 0 v96 []
def v97 : Nat := 0x197fcba1ebd948c8a0507f8870102f9c88701ffffec81027fffbfff0182f9dafc08b985b78d1480fffa9303cdefd70403ff02d485000286d0cf61abb10005b5a59703fed007cc8ca610b1c5fc22deb2880a0180848f0b0481efff037e89e70736ff8aa711fbe26e83a802fff98a0001aacf3ed4a8027ffbbf02e4f0e20622b1c3c73f96a8d1b00180ff8285ad0db90281d580028dd6a001f6c6c100028182c76a0898bc9112fcd5fd3ce3ea94148a87e98c0c9f84a2fa03f0d1d0f2198996aaf501019cb8a70403e7bfef057bfff702398da6ff02d5ab3a808006adfdca05e1b6a831b2c99a0311fedf01a8809e0301c1fc870204ebffcf040bee8c9f15beebc114eb88f00301a985af039ba99306bbc5b146fef6900277e2e9ff0ebeb104ffffceec35fa9ccdc003fc9beb0501fd84ff01b4caef9402a792979e983a97c4fc06bce8019df7b23cedb0037ab89f0381cef31cc5ca9eba1daed2ddda04e1fcd941b6a3ae01e7dde664d3d71c9592ae010297ff070dec8f0101dae8e7030e95849f0325d1b28705ace5ee0ea2c4b17ca3f00403cbf59f01effab007ea81a80305baeda718d39acc05aca6d338fd8585b00cedfba026cfecda011bccf6b7178c8bf0040fe88f012bbcbeec9701b49ffa02028482876180833abdf601c6c4ed059dfad03ec180d92db1f6fe4ee2d8001ab726b2bffe17a4eba33197bbd6e007a9eeb3d90598baad07f8032bcecdd745dec7b10301bff29f2691cd10c8e9bcd838c6cef9b165beafd071e6b5b6abad
def q97 : List Nat := eval% seedRows 128 0 v97 []
def v98 : Nat := 0x1a5bacd0e11b4b5e75abead37e3ad8301ca86f0069fafe9249a91b003b5b79010c1a8ea054ce1b709b38cfa0202a3f6f70033d4feef08cbe201a9fe800023a79f3fef940060fda70f82aad4029ff9a66faf81c4169588e11aaff446a684bce036fad0860209ae86d737a1a137baf092050195afb28f319af10102d6f9af34e6d885db01029ffcff010f06dffa8413c9ff1b0102c3ef00029dbbd70184e08fb300018ff0ff04c7f7f3288580308f9b0195acd323e089012ff3ff01effac5005ffebf06aff49822caccd206fdedb146b8969af505029e87005d97ef0060c8970698c083023789808f17ebdefb05538d8ab701ecd1c414b6e0e9ee08cca2a010baec8442ed8bf934a59d0030e2df8a8f14f5b2df8904daa2a551d0d5dc14eab41d90c2cc0cfbd2880ffbe6028fb8ae0f51a988ff0895ad36a8cfe044b78802b9b4ac894399aac2f847fdc30b0baadc971387ee8b3483e4b6b805f9f79b09c1ffa502c481a801c9bf9277fcc0ab04c7818808d5c6ec44f8a9c84483a492d101f9c28103e0e5f903f9e3da0715acf9bf07059f92f70459d3f9af49e7bd002ccba09701fffad002a7c5a150cffae1018796da43b8c5d2d5020291a4cf3eb1b3c00048e7b3bf01cec4d3a3fa05cdf7a310f2fed901dcec97fb4198a2e4ae34c0d3e93883c5a337a59e99e6048495b864f3e041829087b948d8a6b00188acfea281000eef030196aec701eabbf60103a9a4d70207d3dfc701128a82ff0260b7bab70ca1bb0040bad77f8083000184b48f01d69083021ae5feff01c0a0e90481fe860306bdf0b70180fda7fda5ac
def q98 : List Nat := eval% seedRows 128 0 v98 []
def v99 : Nat := 0x3dda6a243d981e3ea13c88dfd4cc2f5f501e68ca001a9bcf408b2850708e6f0ef38a3b2936794b3ac4fc2ad9a9864b4cacb3cd4cc8301efcec001f6ac9aaec04fce858b801bc1e48b0683e6ce0102a2d7024eaca8919f37c096a9030eb9a48f36dfa03ab0e3e0aa0682fd8202d911a6bad32ad884e23efbc6810989f71fcb92810281d3ab7efab2cd0efe9c984aefbacc990401cdfdb7040281bc9f06bd0419d9cf30cb0203e4ac9701019abff7004cc087021abfff00079bff0243c9fbdf02b58cbb12e8ed96399bef9402ae33babd039c83a101d19c02aee2d80105d0ffcf01b3bdf101e2eed53da38da109cef5ed0ef2b2d10f89ae8ee90013f8abe59f03cdd8a2289ab29ed21eeafd0501ccb5bf66958b0309caaf03bdeed44aec8d020babe4af4db2c7d006b4dc8d030392a88f16a5d3f024bd8b02a2d38d1cd8929a0194daf0019df6c945cef4f345c6feb90387a7dd15c5babb88018581af9be07cb7e4f001a8f69bf80ad0f8da48babcfa9001c7bedb03a2b1a4031cfc8f0194c3f40183c3a60cf30106e3efa73bd4b4ca13abe8880583d9e004fbfea338d589e31bffc5b164ecd3ca04e5d4b020c698e68b02c2eee9b90f80d7e18016c0dbfac002b2cb8c1be6eb1f889702a50c8cb4d532d3e58d7c078cbfaa56c88de5802b8ddde0020286a2d7000792e7ff4eed95b15df5ae3ae393b3014e86c6f70daecbab66a38822ee81a48b0197ce8abd43adf5f20194a09cb202a7e3d20ae6d3a5dc0483f4810192acb5c1c88b
def q99 : List Nat := eval% seedRows 128 0 v99 []
def v100 : Nat := 0x46d5d2d3087ffe8701069f013ff8df007ffdff01c0838035edbd01aa80d23ffffe068ffec4004bd099ef01038bf6df02f2d79402bfedd1004087d704bfe7b81981c6b005f5e5d91db3cab5b203fef4843fcc8401c4feb1fa0cb6c38e9106bddff67dc0d88806bfa1e030f5c2a69b26a2ff08f1c10314970b04bba08f0003f700018f06f51fd88c01e09bf90401c4c0970703fa80870208a9ceff0ee5a485019bb7a0f50001beaca73fbbfc01c0bff802bdc68505f7f29505f4813fba84883fc5ec8078f4c1edf30abebba9068accce59d8dba046dde8d89a568013d8ed0382bcea0614acfaaf02c898ffa45a9ab0f2b00004ae84e701d1fb9d0418808f63ac029dbc02e4ffa60431ffdf5699dd017bffff01c6808231deb5018dc59ef52280e4ac04cbf18249a8b1228b8c0191f4fe04edfedc0101b880ff73d4931dfdfd003dffff03bdf9db0effe0d43ca8b29508839b23b3fbf4021ccfb980ff0ecfdbfbab1de09cd78e11cc88ade956b59901dce6bf0010f2f709fdfd14e18002cdb2880ff406afa3bd0521f0f49f0193d7ec886698e0a004938ad2a5b22cffff8b0782bb8809b4d09501a3b9b1b028baff88b32d86cefea10249f6cddf1fb8b4a807a5eb9a27928fd104ce8bd803988328ebd0049da5d07f8dbac101b6909087e903fec3f650bd80e2e053daceb002e9a0db9a0517ffef0301f080870603f7fbf701a6d4aebb0201aaa5d702808089024e81b7ff4fcba9dd8e01b0bc9cb58002c1e686328ec10302d6d5af0185a1aadb0191f39f071beac0ff15b5d42ac8b552918fc18401a5a9858c8089
def q100 : List Nat := eval% seedRows 128 0 v100 []
def v101 : Nat := 0x18addfd151ccd3f42fa9aaa204e78c8835a3f701db97bcffd545dd81e122efb9b169a8aef3830114b1dbbf29c1d3d915c8c7e066b2e8a604c7f837948c01b9fffb073dffff7b808c8c52a587a60f87ac90e243eee4bbea14c0f0b3a90029e69f8757fce28c78e0c901b7b6eedb9501fb8e9e018cb282014395ef01879b02b9dbc006e0f3a919dcddc9018eccee9b0421a2dc87029aafb3003df744b19046a78ac80133dd8de6d70412b4bfd39f1ee483a5a051dcc196039608dd419ab70caa03e7e53ad99716f1b44c91f302b4f9ca08c3cf851a93c0990c1aecebdf0edffca9198e8fa042c8b50517cdf8c74de884980397f6bd000dcbffc9d705ebeb00098cc8e701cb8ab59855b4b0d5ac050395cf36a8c5013ffff4c71688fea523decf739cfa08eaa38311fcfc88050398e08714eeb50a0a8aa08f0042c1cef70183bcf28a0a02d8e18f1dd5cfba01ceb681e29d2bdee1887dd2ddd962b4cfb7e1000dc9f4ef6eb8b4d90101a8fb8bbf02c386bbf00adbf884f20ce886edfa47b7f8f99b3de9cec1139ddab905caad8306b7ee9405feb5f1189d9f8912969d73a6cdfffe40978ec265f3f1b273d8edc01082a2cc308180eb0c92f7a117c9ff019df1ad02cee7f9058682c6005feff1e0a77efe86fa01918583e94784dcfdb00ad5a102fbb6fb01cac2e1be2698c5992ec4cb954df9dbf48a01ba9bd5fe02f8fd8eb809c7f2d78d01e8f2c6c00f038080870e0e818717b5c30203b1fef70105c380970f2d809f0204afff9f52a09df308ffe2d509bcc0881afed8823184e8890901cdf9e732829801bffcf980888d
def q101 : List Nat := eval% seedRows 128 0 v101 []
def v102 : Nat := 0x5be9bb62bca4813baa8be8a202f3fce5e009dbd8ea21aca1a6dd18d1de91880308a080870a0f9fff8754fd8f001fffff081e80870c81c083016088c4f706ebeff06c88b805dab7e824e1dd09a6d08004a29ba012d0d0e1559ff7e108abf8ad4dd1f7d81fb28fbd0183dcd8f5040291dedfdf75f6b9c3a102a8ba830117c79d8f050fb0bc8704d0ced2dc82019295a6fa0bbd9dd90280bdcfa03ccebf838d359d8ec4f80996ebf40186e98db62ae082d40be3d89c0b03d3cdcf01e8d4ee0209b6dbf71c869bc40ec897913c89d7c050d1e91cf1e59a1ea3a09b3bff878a0910d185e0ff61fb9cf3e921cbedaa02f6f3ba5ee8f0fe56f89ce08203eb9ced0cdcf50486848e028fbbd60cc9d70125c08f028ab49901c0b7e2c90107c0c7df17a294f26590960382a08220c7e00690c2bc6ca1b7c060b2ef8070aaf9d5f80ab59a9161d79f8822f59f820901be9ce79f019382c89fc27fdbe7b67084c2ce905582e5edd8048394b006c6bf8901a8cb83cb6fcacc94a904e7e4b10182ae9dbccb189fe30990e3dc02028486ef059aeea814ffeee564bf81d302828080249ed40196c5f80186c784b252e692ba08a7ccd0588ce5c9fb128cc8fac111b5b1d63380bec909dfc5e3078bce8e6adeeea004028080870801c5f5e703cb81940784bca318ecb4ea0002c6bfe73cd8d09c0ec9bbce15f9c5d922a286d830b8fb910198fe8003939f813ddb8601fffbf665e1a3982fcd9ecdd30815bedccaef01c5ead1c222edb2b489061cc7f4ff16a99e3dbfc3890aea8ad952b7bc921be8830b93bc8e01d9a1e7de87e9
def q102 : List Nat := eval% seedRows 128 0 v102 []
def v103 : Nat := 0x78bdcb8d0bd8890906e4898f20aa8d9b0cbccefb01fc820180fca28e6fafd9e369e1a6a8840001b4fc8f02eaffec0ac0e09c20aea1059f9fa6028b8080fd0b9ff6bd03808381019afff88b018cb5808f840103fbcb970db6f0b202a38da92ce6e1960bdc93b60047bcfadf0195a4d3c1039ca58501f9f3e950d2ec9928a881b7832ebfa4fb7c9ce080018bb9d898fc0fbee69501f2b9dd840188d19880018c8de5e0018a93f5dba47a86868c0dcbb9900268d1d9cbcf16d3c0be020dffef04a6bdf80284d3efa111f780489e9ce90050e9d4b70188cb82ec820adffdad0190b9c2b2006fc792f701839dc2ce2a9782e31385b2e30186e29597800176a9deb70ae2db049abea825eea1d06adbd0eb01a88bacc8039be1f6bbd20585fabc019e9789cc2d96b3d340d5970184c2fbc2cd7cfbeff26fada6d4f84ae5f101d1ed91018b9eed0001a7bd87018282c595950291e7c980b10003e8a0e7020bef8f02d9a661e0b70001ef9db70aa9f9a00fd080880204948eff1cebf18b040483fdff0bd4c1e50501b3a9c4af0bd6c10580f3f4018589b84582f6cd35d0a68b073eabaa877bf4fe3ebd8fc2e801feee84ab058ab1e0f53785ce9b940d05ffffa70a6a808187051fe3df04b5c6830aaad1d97ff8b10fea47efd471b88ceb0c03fff7df077fffff7ffc860184f9d70310bfea8f0672a08cc749e2c0549cf0018088880385de822df5ab007eeffab48f0403fbf097010281fc868cf70ae0b1429b97149fd407e8ff930ab5ad21a0fe04840380a903dfe1b204a3b99a31ccb69201f1ef8b079a94e909a2a72eb69f010198fbbeb70192fba9890201f9f29282bdaf
def q103 : List Nat := eval% seedRows 128 0 v103 []
def v104 : Nat := 0x105dad1b48702c7ddb3f95baba90481a8f2cc8904c5c1b40530b0870114b9cdaf01e0b681b20525afa0df0fbabba9032985e1f7019291ee8d01a2eafff3d811f3f5ac32d4d911acd5a90283e0b3a829c3c3010189a2f0c8bf64aed1078dd601a2a5b0c9951be1eb33e5abf301cfc08403ece6e9ce8301b9ffbf9802f4b4d102daf790019e97d7abeb01ade1f0d0018989002a81df010294d4ecf7ff439ab3e428ac8301f6a5c99901968497d389030780870504e3908f02e8b9cc0bfff5e201ccbff93edfecb046c1b8c90186b02abf9390029eb9a314d68f9c27fbf2d8000fd6e78f2587e3a60687e2b90591829066fff81ac495a438b8cfc8678883b804b1eff20cc2949425b48d890a2782faff0193f3970317ab8c9f872af4e0d4d153c493f1c30208cf000398e6a70ffbec8b5699910fc9e0f50071a48b872ac79f9102b8dffd09d7908b070784d08762c994c901d8c7b109c197c501abca8829f6e128b7a201c1a8a1f409cdfba92bebddb3a9039fc8efeed907b4b6b001cdaa900e99fba4020fb5d28f02bca4d81bf48b9b56a3b8b101eccc9826c58aa801ffaee9fa0145de9d838f4cc0d4f38102b7d5900402b1ff7df39b0ab28e2cffffdc0186d3f7a802abc9a3d95ba897d601a9f190fdf838f5aed616f9b8b912d0d3ce018faeeeb13fdc0102febe873cf5c8b53bd988fc04a9f19b01dbfc95057aa5af3af189a46eece8800cfcc9a0628c8102fff8b22db6bb4b8ff3cafd2dbdf10542bbceffcf000bb8808701e2a5a3ff0d0182a98aa7558bccaa34edb21886f31009bccce734fdf3f109909b006bd9ffbf02fcff8a0fa580f36de9e89b02a3f7dbeca7da
def q104 : List Nat := eval% seedRows 128 0 v104 []
def v105 : Nat := 0x9fd8d01bebaf2aef401a8f283850196e8a7d8006792ecc712ee8f0190afc7ea9d0288afa00008fccf97038b87f3e0019d85ef98c00696839ca119d098d9f00102e480df033ffda70501babfffff01bffc8201bdc184880480f1fe01be85f93ffc860203808c9f0505fff3e7010c9f0003bfecb70501c0878f030185dcbf67feb412a38a0001fffbef01dfe2a16ea098c43b9c85b850caf312cfc8943f99fab33af2f7d08c02f981fc8a108dd9c1fa0bf5ada68060f8fab3f8050481e89f0801f893ef2eae850202fcecaf013fcbe70cc3b3d60101ee86d7010ffff7f7001fffff1ef2808011d98de502a4ad9c840202fce4af0184ebfd39cc8401beb09602c1c3e803bcd08205f5f89240fef7f52c97888c01fa84847dccb0803489ade88c06f2eaf0019ac2cec1018294d0f05efc92e002a8fb9bb901bb91b2dde801018cbec3a9df01b9ffd0a58405e8be860697c2c831bece08e8bfac02ce8090017bffef01f7ffe90180ccb308e3ffab02d4ee928007f3d78213ffda03f880c8019aa7f304c5f48408c48b9d05fff3c558c9e5cc179e9aa40c8acb18eee5e319f19c910e8299e40230b3e0e70290e3fef03cf4e796a012d18d808104c8f9d080048cfec3c81dbfd95ae3eea289038488f014a3cb05c3f2d30009f5cef713eeb3811aadee8502b390bf8101f6b5a9a806f6ad8ad2dc05d1da8501abdee4dcb9028fd5ab8101c6adc7c659fd98800429c49f029beff502f4cab602e9fbf1950ea1d6a450f2d0ccca5a9ea1d8d027aeeed04cc48d9946b4c0038897d40194e8bd890ccbf98102ed91cefee4000a8a808703019d9fecb70002d7f7d580ffff
def q105 : List Nat := eval% seedRows 128 0 v105 []
def v106 : Nat := 0x587d5cad001d4cbf4fd98059ad4e5810286ab98e2e003a6aaa708028aacb9ef01b3dae1eee0249991ed8a33afe1b458f1fcf50f94e28b01029993e701bda2a0ae2cf9e3fd14a28413afba8d0206ebf701c4ebfeea35bea001deb2f5f90bb2ed9504fff5c454d0c2c3846c95c306e9aeaa0de9afbd92729d9bcde109bab916e38dcb04f498d806d99de42fa2eeaa0106dd9087409ea3fb01b6fccc8d71a5ed06850504ca95ff029aec966ceebbf352e5fc810280b9dea80884ebfc058abae6a08807b7a48001a4d9d1da01cef69ff8198bcc03c99cb602fbf49d0d02a3f679dbfc03efffd21db1e8be46b8dfac92018db5faa8990002eee6c582ef06be9cfe000485af7bfad202e4b9a201879802ced69d015ce48fcf01a2b6a7f8139b8fe15687db813ff6c488018789b6a6798b9efc11ad96986393bf96a203a1e8ace00001d992ac9f60adace0c30601cdffe7cf568307b4c24cdb850031efb703ecd5eb04acac01eee6d001a7bf9a0ac08cd901e2daf0900ca2e1b420a254d3b7b14ce993d40397f6b908c7c4881b83e4f2d20409d2c0870301ffe69f039588fc8a01aadfa4f48e030285b19087020298e08f6ff7bf1eedb300109be097018496e7e101bda6978340d5e5880d10fbde8f03e1d1c57aa9e0fe039c92e1f79005e7f6a93986dca9029ce4cc9a0281879b857dacefed719ddbf5a950ddc1dec9030bdaeab703e3bcf804f9a48502faa386c11bf1a89fa001aa81f8fba225facc83021c848c9f01e6d589c5ee59d8de8d0218c780df01bfd6ffa90205f0d5a70190c4a70112d1ffdf428ade01978ba0a8449bfff90193e0d08908cab7f30388a4ae91f0a8
def q106 : List Nat := eval% seedRows 128 0 v106 []
def v107 : Nat := 0x2a4f9b7f003e5becd0289e0a3e6cc01f9f7e5f901dec78ad4c81ac5f7c81cb9fb0486ca84c406a3cfade1a8051eff05afdfe60402d0808701a5acd10808d7af0107eae71897c5fd0189c9ed003fffb5f72cdaf29b01129bfe8f0297f7e50302e1c091cf000887efff01fed108c68f9075b1fb847c8e969008f7d7db7df6faa0a501fda1f794029cf4858803fdedb2fc4db1f903f9e48cca70889ebcaa0b0897feff086080870101d78081df5e030697fee7028da6a404b1a2a905a9ab880e8083910193ec41fee5aa01adfff7f00aa7ef0101fffff726ffd39d01c9bec08e35f68f0103bf848f09fef18901eff206d3b5b101ab96950401fdc193ff05fff19d80ca0195818408debf8004ce92079db1bb0990f7002880cf0edc088496f662da936bd9bff81db5ed0002d2e688a739ab96bb03a3b6b7814cad95eaab01a4a79282c902d09781020eb7fedf5fff8e0406ffff8708fffef4089bff861083818c01188cb9e7019ddd87a670c1850bfca5a02fb1daa201b5fb80c210bfdf840fbdff8607169fe19701d5e0f8842c8dc8f601f990ffe41dfffca655bba4c502fb979fc013f08edf820bcec08201d884b1918a0031d9f7010eb889b703dd9690fe2380dbe4099de0acba8301d1d0a9fb64d0dff173f7e782c0039dcae0f970e4cfd6c307bfff8804a9fea5b026f4abba61cf990074e5d0ff01eaf7b90181d4e88824beb4de8a01c197cef7e105c3e938ffb95fd9f5fa21a4856fab848601ade682bbf309f5ffd505b4ffd4018bfdeb03c8f09cb24e97c201e3f6e5e7f503bce6c00311ee82b745f3aced8201e5a98ad5a327bcc0d5fc19d8f6eae103c697b8c5f298
def q107 : List Nat := eval% seedRows 128 0 v107 []
def v108 : Nat := 0x1b8fc2f00209c0df0bc8c3d30297cdcdd033b6f4c00106bb93f7599eaf038f8c960201f9dfb4f711e1bf038cbda79cbd01e4ababfbd002a9979cf69813ddfbbe0984b1b9033efbe9ef0394c6878913a7df8002feb883a00302a4d2869ebf24fc9e9801cabfd9801cbedfa906d595eed202d3d3e5aba908f99d1782c7bb31f3db8659fcb3d4070a83c9a702d4a6f5b802dba3ed05aca6d60295cac415a6eab601cec3a8d01487d7f508c1c5fb01f1fbfdb018dfb5e130d5ff8818eff2b101979bfe07c1e4f1018bc1d3f38e018fd9f9a1e8051bdcbeff0004c49cf5e7118e808501a59fcca402ec9e8205a7a98005aacff00bb18d910bd486f90401ffb7d48f0106e9f48f09029bf597c8870101cbcedff706b6caf49c1efcefeb01d39aee809c08fffffe0d5ffd0107bf9fe70813c1c0bf021ebfe704a1e1f48013bebc8901bfbdde12c824c6dd01bfea8c01b2fff1cb0299f0c1849906b18ebb001f83f71095dbe901f9c1b89b02c3bd8dfa1ea3c7aa51caf8b2ed5dc68fee01f78685bb02978783ed855290841f9babd41782828a0102909ec48f0196d49ffb0012e8df8702029690f6a7039bc6ad8d04aca8e5a048fffbba028d91a8f4f203b389c4bc0175bd8d8701d09ca5b38207a7ffda0ad88090029d08fffe8408dbfef004a0d1dcc80292c2f8e4a20ac9c28230d6f908c4e2d06df395ee19fe8cae02befcb7c91a83f2bc01bf9fbbc9049b91e211a4bedd01ee81eddc4394ced21af7bdd93eddc12a9abc8c8b01e3b0ffe6c90383a7e50123bf0ab2f60108bff69f0d93b39c0dd5dcd602b8c5fb98000386c5c0c706b8e0a1bee1031bafe7d70498a8f3df82da
def q108 : List Nat := eval% seedRows 128 0 v108 []
def v109 : Nat := 0x909f5ef870416c9bcff03d5c687c168829bb6cb20e4e753a9f70201adfaf58703039990f9df22abeba002f7aea7ac8376f2c3029ed3f1b9d4049bce97f502ef87b8add1010cffff32b6e301178dbe870006b9c09f10ebfedb0bbffec9059dfca6b80ecbd6aa01e9d5c311d1e9d010bbfeb9013ffeff01028acee3a746959ebb02a4e7bccfc846bcabba81001ee8ff0b91eafb020df6a2f8c5ff068d85a9fb02d1b6b3c2a807b39ea3900605c0eaf701a795e49a0b9fde0102a3f710e7df079e8bac03dab9c50f8f9f9c399dcf1ccd8b0805c0d098a741f59500059cb9a701a280d9cdc801b6a6d8d2b37ceeb1897485c7d557ffdab805d4f0d5dd82040adffdaf3a9ba3b50704faa081b701baa785014b9fa5ff0196d89102afebe5e6099fefa102cff6b684fb54808307bfff8c018ad48101bcafb5058bfaf1843ffb8302c3e786bd8465a9b1800005bdf395d38f047f28de0fcfc08601ffd6a204c9a49c02d0b19115db9bd41dfffca4011bdbc0870a858eebda02c2cb8a98a80bd7afdd049a8490a93acfd36ebeafa502b892850291fbf1b2e205fffff47dd7bce401a3b2d1db02f68bc5d201b991840fe1e2b802c384e3c8d308aab08407d9b1b7cd800385c3fee202bc9eed9caa02098ef7ff0fb2e586319c8519a8cbed0313eb878761c1d7ed03e9e7d7d502b4d4fddb80029485e900028da1a2b701e9d484ef9b01b192b9e964eda19802ee85b9c001d2f4d3a002a790d09102a1a5c5f8e007d2e9def827f8f8c302d9cee6d6000a80e4cf04bd84f414e3ef890127b1feef1da9e1e13edbe4a201aaacf5a802aeaac0369f90a01dc0bd0101d199ff1bb495fb01ad90888e1b80ddd90214f6ddb70009bde0af02d1f3a0d3019ecdf7820184e0d7cfad0997e391de019e89e5d3b243bcb10006b1d0bf03bef5c904e595ec9ecda8
def q109 : List Nat := eval% seedRows 128 0 v109 []
def v110 : Nat := 0x1979680810ada0301aeb4f3bf01fb8af903fccef5c201b2d5dc9001c5a186e4c909c492e98e01c1b7df95ae0002eeecc2a7000ce38adf13c0948809d3ffa00180b8aa820102bedfcccf189bb69202c7cb88068bbea048c8aee958cfb1f001b194b1883ccc98d0fb02d5eeba8c891fdff88c01c0a8908601a097c3fe015de8b09702a1c2affc03fbab96fe05efc58c01fff88311d4c398040ea2fd8701f5bdf8dd06b8a7b4d6ac08f4ced90f94c4ab0c89d9ca5cf1c19b32a3e0cd03c6e9bca154c6a5b91f9ec4e30389b98dfba273f0841fa6cadc11d7bef206babfa1158383fb0cacfceb02c2a4a7813a9f9ca100039bff1ac6df830302fbdff6e700069d99adc71098b4b3d82db993dd8b02c4b5a4a1e902d9d0af9c78cdff890301ba808778f5e1188c809d0cabb89303cdd0a39ab604f7e6ebcc05ef8eb5d80ea2fb02fd8ab1cb863496aae001f3e5c3d1048ad394cd02a0f5c0a19901e5f0dc8b06b1f507e7e78a04aeb19bd002c0a0ddb99239b780b588050cafd0870205d0b0871dffd08d023f01b692c70201c080b74ab6f08d0717ff970007e7feff08bffef302be81839d0cb09da502b69794d86094a743b7cdf3010bffe78f7ffff601f29c7e89ee03fff7f824ab01088080870503ffe7a719950108afe5ef03d1b9e503febabb02fffdea12bfc1dc01e6dfe68a5de4d5fc09f794ba77989595d105d3ee8c8519fc82a3f00711f8c0870a189dfdc9df05e5ce85b807a69df5a101bac49de3ee01a3feb90217d7050cab9caf0105c2b8870ff2041ab5bb970503b8a58f0509b2caff5adfbafb1bedea8904d09ea7fa07f7d8aa03fbf88905faa7db05f9f3dcaff88b
def q110 : List Nat := eval% seedRows 128 0 v110 []
def v111 : Nat := 0x6a9dce03c190e50210a5e98704bee2d38503f784f4ed890135c6fd871de280800887c9818786018591b90fb5ebf005fdd406c8d5f8be25869cd86c81e4dd03e7f5c187a008218080870efdfefd034280870dc083820001bffe97003880f70ec7fd8a0fdffdf8005fefb4870002d1f0b1b7033dfed745ff800efbf5822ebfe8cc0399a0c4b9089ddf8d3081dbf9018b8edd3ffefc0f8080810effc29302ab80c6fc1ddf92f248e5a98d20ff9d865ef9e79403f0c3bc8607d7fedfde26dedba103d7e0c28983018ef0850f82813cb3888d07e0b0aaa00485dae0d812bc838e98a57e858b0ed7a1f9139ffde220a4c7f103d3f1eab49b030989f0df01b3b9ebaa050fd4aa9f03c69d9aca24f5bcc901ed83be9e03cacddba9c305bc8293e4037c8aff06e89eb9e902d4f6eea5dd06a5a3db80019a91cdd004b2f3848a03d0fae181d004c3b4b6d09904e0b7ac980001b2cfdabf03c3d4a48af102daca9becca03ecb6edf907c7bcf199a90a86faaa06caeffdf34798d89902e0abc9f88248b2a3b2f00dd9928522a6ebe40e08d79fdd01fea8c09b000380bcebff015e9bb28f1c81a508ebddcc189de8bb09d8d8860395d2eb02a8ae91981fede6e62a90bda50aa79c8317f4a881039acab08009fdc7f0018b95dd90a21eadc3929801ffefd7f9da01e2d7b493007b97b7ef0383b48202e9b8e19a03f40591dca2fe209f9fa301b3b0aca901d798c826e2d8c10a978ff58f9816fb84a9038fa4dac55ce1e8cd0103a2c49dc7ff05d4809dbd05ddcd82e4f401f0030d84f69705d0f20307bda7ff219598ea0431b385877aab8eb002acd7f6f106beafe3d9d5ca
def q111 : List Nat := eval% seedRows 128 0 v111 []
def v112 : Nat := 0x16febfdd0cfef2d98ea90783f9800b84e3bb031cb299c712c0fecb04daccbeb1906aa983ac01e8f5fb05b4b3b1ce8b06d4e75ac6eb9b01c7fff6d10abae0a923e8f7ce0026f9d89f04bdf7b0a60bc1abe63e86d38c03a4e8c583059392d901e9c8a8f80284c8a9a923e4dfe10192ece7a8019bd9e1379083b004b6f0ea8f82001ffddf09c8fe8308b6ffe630a8ba850205e2ebafe73bafc0e21ba2d5e001848dc5e00010c1d08751dcb5c12dddb5e90336cfe89702b899aaad03eec202d1a9b301f2ceda022989dbff01c199a8952ab1c2fb0803b9cdedbf04bbe3f68ec905f3e2b08102fffa808037a6edf91b98c303ce9bd6a00028dc8cd703fd159fab8203a6d4d7fff009bfffeb0a87ffc906b3e508e3f7e8ea02fffffc01bff48209c0a3a020bfdbb805fff9d104818487f304b488ea9e811dc7b6f008fd91b6f801a1fdd998b00126e5ece7019391c3f504b1d8e9968525d695e80ca4f932ebe0cd0aa1fef506f3f8dd8201dbcdaa8903939ad3ea0ab8ad9508fcba8ac204b3aad5c0049cdc9ddd8203a9c7ffff8d08f9f904cc6ccdbba40abfb7808804a2d4e6b48907a78ecbd907b1998ede0fe181cb0180f4e1ae049bc297ceeb0ff3fffe1af0f4851c8ff1e003bd8b9bd52bab8101a8a2d7d259fc8901c585850208c9e886e7020cefac87ac9f01818082a10ebdaf9dea10a18a880488ddbf8df91090f0ea9581087effff2fb081b0019ffec60efffe9001b3a0828c0306a4a086df0afaf240b3f9b50fd8f501a3aefce3000bf9fa9f14d3f4e80401f683ecb8a7010280a9b7ddff0003a680878f037f808707df8b0f8296dd0fc8a8031599d8bf1cf586a80003eea09ca7020fd1a1e70009edfba703cba3b8ec0ad5c38c0ad6b3ed07ffe7aae3aad8
def q112 : List Nat := eval% seedRows 128 0 v112 []
def v113 : Nat := 0x4d5b1efa80125d2edf71df0b2920481c2b002c090a18eb1010da7eacef723efc08419bbf8c4cb0386a0979fe1015bbf04b7adb10417e9a2cf328ee10740fdfc8706d88281038e92c00b91b3edc011ecc3c002c8c80005f6c8af70cfa3c805b1f7988901e3acf8f001d9ececf69a0205edb0d6a3df0591ffd1a00104b887b38ac702ddb8c0d854f59fe907a3bcf8fd05f7dae2e005d6e9eaa3a831c5a3c911ff860fa7febe07808189041ffebf14fa96c00385e8e12efffc8548ecc0884895edb209deddd7ea2bb2efa034abf8f807929ff2e802d9dcc0f48102fac280b381219782f971e2bd37c08e0699e016a3a2a901b885ef01c8e49f2bd6019d80e907d0ae3ef3fdfa47bcc29066c4ed0ae3d0e0e32bc0a39206dfb0cfe8219aa7e5b6c123e7d5e1020adac289c731c9e18805b4b0839ec20001b0c6a7d70786f5b00ba9dcfcbfaa1dc7fad409f4c085b0038ab9b7000bb5d2af2aaa80860315df80af05a4daa1acab0305eabfdf4280e7dc0aa989d5a20effe1880581bab0eaa404b18d830b83e1cbe9950113b8cdaf0893d4b8a902cafeef8455d581058fdcacd88608bbc0ad88020ae8b7e8ef049b8dade0c10a88bb93c905829ce9bf8304b2d4b8820fad8ee095da0184e7a2b5058184b8ad8104f4cdccb3cb058dc48dd8028baa8203d38686ad8939b5ed13c191fb0a84c5b8f803959ca2e304c7d4bcca04d88b8887e64a9517b2de010cd8b8a702b4a9d90006b998ff24d6aeeb17fcedde37d88b880596f7fd9a15a890a503c6daf9ec0005e2fb8fff02b19c8dfa04d7f198e5a95cea17888537b1978603158a97df02e2890fff91019df982b9049c8489e10709b1bc8706caa09b02b0a5c7e201d59bf701b9ccff9e05cd9984f532f39a9c09ca8bfec4f3b9
def q113 : List Nat := eval% seedRows 128 0 v113 []
def v114 : Nat := 0x54c5cda60005f683daf70199bffc9412f8e083018297a70205f3e5eb8723efde9a01988fa991068cd799d228bdb3d0028ae0a28cb208c6ff884896ec8caa0e9fc6d7d801cdcdcfdd8102a3dc98d0841ae4fde167dde6b102b0cd8ff302978e8c82021b9183e705c5a3d0a13cd0d7011b94a0b704adf50fe9c4a401f5b8e3910bb9c394c126befcc0018498b114aade9e85ce03d4c4dddb01a3eb86028ba5830daeecf48c73c5acd006c9ffe4d5981b96c4a30bbbb48adca019e1f337d2fbb901a39087d906b082f9a80385d7b4890297bba4a904a8c2b306a2bda5cc019fefe881039adae2d1bd0388b69bc6d240e6fdfe080cb985a7011cf8ef0383fe0319bffcef29efbafa01058db0c9976aac66881eb2c801a6d407e4d8ee11d9e39027ba99ca2dc7f32685ffec7ba6dfa8000c88f1870140ccabdf0b819684a608bf9cb35ac4c5018beed3da03e4cfed0326cfd087016bcedbfeff05b7a7cad5844cdfcb8a3fd6d98402f4b9d7fe03f7fff0a24eeae0eb0483fcff8b06d7c30006b1a2aef702918285e17ff9fd0cf4c2a3b2dc2ad48cb918a4dcd105ee8cf5c00590d506989999b58e78c5870204c88e871dcfdb880c88ff8a02cec2d30befbca4013f90bab70792ff8dd304b6bc818327b290e86ac7f775888b8506989583f80d90d4f7a305fdd0eba08803ccfff3f003e89fd0e2010799ba9281d70af9a4ddb0021df5af07bf818e8504fa80cae319ae8f9b0effe0f30005fab18de3cf0009a9a0808701b78a910661a8c88704c3fb87b6d306ca868a0680c7fdfa8a06ad81cd020399bfff0ccebe8608dffef6059fa7e78d47fbbc8004a8f9dc8001838384880c81cffe12fdffbd06ffe7fa03ffffec2eebef1280c8f20a6702d2c6d5011898beef02a2e2990397f9d53ffdf7e10bffe5b9a39e89
def q114 : List Nat := eval% seedRows 128 0 v114 []
def v115 : Nat := 0x2c6eccb99801ad9a4c90ac186b3fe14e9fff007d9fec9c208d3f5d2918d4bac83f17c9ba5b8099defd8e4128190c3c108cfa4908c84019cfdd49006d3a0f1cbf924b3fff519cbfc89059fa38011dfb6ff9808cd94e1e5883efcd1239baf01879c43d6a8ce019a86ad019cfcc2a209a38392bd06f99b8ca908cbfca9f7fc0fcfcfb58c19e09ecdd8f910fdb4899807cc8effe806d3d3959a02f18d9bd1088ec4a2e6f40f978c8e9cd0118ab9f3ab93209fd58312ecda800e93cdd33fdf82b57ff78b02db24a1ad1ffbd6d1020387fff3e70be6e1e8d3268af555fdfbab05b1d9d805ce8fd50488d8809803eba7b8c2ec1fdef0808a020180bf3096c0841198c2b6c303cee7a689880707e5c081af0abfe2d31fe080649fb8f1078bc185b80670ffb8d70803c0bc8f17bdfdfe28bff9ec3abed10006d5b1ed972ebfd2d40cedaae805a9a1b225db84c507e7fedf84ed0104bbbc8f02baa2d5011ba4bc870217c8bd86ff1087ca9f86d8118ea2d012dfd2b00ad3ffa87481d57dddf5fb0cc2c2d48901a18df5f110ebe50eecd3988d04b0c9a7dde90391a8d58ca8012083c08703028081870c1e8080870301fffcf70ebfff85000ec083af017bfcdf328393023df1f7df028e8085021bd1fcaf0106c5b9cbf707f085bb8b0bc186823fbe8b20ffbbf821bff8e204b6bd90a402ca80bc8107c89fc4bb8a2e90c5fc13b4dae00198ddd8b6070ed39d88ff2580fae5bef12e98af810193d4800192b0e33bc1958303cfa5a4aeb403cfd5a5fad82bf0d1e10be4b883fe06fde687d948b3fb89039284dad6048bff89830796afb2e69e19f2b31697edafeb05a88abcf18104079f9f9acfff09a8f4eda0e203b8f8b3a01bcb9c89dfc872cbcefa07dcab91c632959af81db2b50df6fb8bda0de5a395daeaea
def q115 : List Nat := eval% seedRows 128 0 v115 []
def v116 : Nat := 0x20b3a3a20badcee0e8f83df48802caf48803948787017ca3d3df37d9c0ee90e40b8088cefbd3012d8bcf63a2dd02a3ce072ecdcfbf50d9f1a90115ebbf9c9f0014f8d0f70ae58a92eaf977a4cbe004d391e2d1039382a306a880f216d2fcf7e0ed2f95eb0b15eca9fbaf54d481ae58de0ddfb7910215bef9d709f5ec80820abfb3d589810601a6df2dd3d5a628f08512abeae401fed5a114ffeafc8a0a92ecc2bee915f7d1d386cc32d3feb626af8b8b01ae01a1a327fbd4820225f9d48703daa6d20996c3861489bdc18c01aad1f1f508b8b2bab807c9c1d3b10a8eb68efda435ad84b356abd22cf2d2e11d87fd9b25b7cc99b43afdeb08aad1a8d9bd7bb69ca00b91cd9fe96eb1a09207ad91998a0788fb800ca682b1b10a8d8af0e2d31eda9dcbe09c0009f985e6e18f09f9a692eaea07aca0addfe013b6a8eef909bfd6b3ac832ee5ae03a5a39b0019b8808710a28f9ff563b0d895004fd3ff0102f888d4870101cbe880faaf07f3fffee9dc31ca8a0166fe81ff03019195e4970abafacff003bebe80820488f694e80ce1f99b098ceaf6e801f5c58c9406d7eee1e81cd6ebab89e905099702bef4982491c981015f80f08702dabcc98a07a2dbd4834fd49d802097de038cfd9680dc0193b6daa6c9060581a8e4b3b702bc92910af2a5fcb0f905ada8d8dc010abdcc838f0201bffe9f0028a3ff9707a9879fa90ba8dcc1da01a7d7b924e6a29204dd82c0b4c10188b793050490e3d9cbaf0f89f9db01238dfd9f49c4b6eb0f84eceb830cfeed8d1dafb38970e0c799379ffcd90048ddff970805ddd4a5f71bafd08008ffe5f3ead906deeaa1b0020489b0b68f18b5890eccc5eaf811b5c1024ec5def70bffdc8206cd84c4a48d0580808911e88082c622bfccf30b97fcdbb008ebc2d2d59911edede1e2808c
def q116 : List Nat := eval% seedRows 128 0 v116 []
def v117 : Nat := 0x77acfcc80efcfdd0a5328ad3e250f5dbb806b0cce807fddb801ffffbf30696cca002fbadc28006d1f2ced677efd29b0fc7ffa2900202870026e1bf0da5c2d792a106e9b18ed00188c6bcc90eba9783c90b9292e7ea1bcfd798a5f00d9deaefaae80ee6aac4847dc083820cd2e6c9a40d84cea9b3a01786cefa9ee2021df5a7a70ff28a94c30a9dc5c6a30cc4ebcec502aca2a6aaca01d6b7f999dc08c6b2c5cc930001cdffff050199abf88f0005fe8b972da7f6ad4cd3b6bb0aa28cd0f333b5f0fa0cd5ea91ba4ddffbe6033f8dfe8f01418ee3e701d0b4899a068ba9a5830cce8ed2ad8d0b81ffd3fb03c3f5f08c0101d2dfc1871595caecf002ddd5e28d13c48ca319fed8ba8dba018b9ea3c8020ca7b29fb2e70002eaf3a710a49f908c09e78ca58b0291868d01cd9986089d93ded40688cee3810cbbe4beb10c8880bd82d36cbaec8c0ae4bffff102cdffd1890ec9c9dfffac49c7fed67fc089820dd9dbf7a209b8b3d1e90bfb9af8a38602eac88db20dbdaed9000bfcfe86d716e9bcf0b25faacda808f0bab88be501bed4ef013082ff05fcfcecde06e98712fbbfaca20bd9e8e1b4ca0dbfbfaebd016ec0838f0106dffe972afff9d60c9fff820ffffdf909f2848ed20105a1fb96bf01e5a3f398059edcf18c013a808097020ffee68f01b09e8de52ddfeec305b284ddc50bf79730fdc0811781808403e882eff857e4cbca38c883ac0bdaefa4c59a0021babb875ffffcfa010db1c88f2fcc9c030ac8a9e716c2a591803be3b8a91fbbe201bdfcf89203af82e8c8fa0107dff7ffff0b8799d1f114e8ecfeafbd448986d90bbbc2adb8880204f48087021bbffdf70cb9ff8306d3930247dfa99705e082f33d9ff7f016aebde5ec179fceedc4cccb
def q117 : List Nat := eval% seedRows 128 0 v117 []
def v118 : Nat := 0x282c7f2aa01cdb7f7f811fb9280a48347bdfa8116ffb8c497f40196c5e4c34992a40291e402f4c7ef49f08b44e8d9d21ebb959b8e000184a1d08f28a6f0f00284ade489798899e27ff995fec82f9ea49ff3b814fffda49a0da5a1eda80cbf801181bc8ee781029ca78b921398f8f3831f81f086d533c0abb7d99104ade7b3f12fa1f38d94b121fefdc7e6d90401e8f1af02d2fec325fffeeb0196cae2d90107fda2df06e8d7cb900017ada0b29f20a0c0c001a19eb99240fffcfa068df2e78a02cff9cdb205f0d790c907d18ffdcb90108986b0f907f0bef9bee0010dbbc0a8af012ad4dff711ae808902bcbffb1995bf8a01acecf8800df78089805ffec08501febb85029ebcf4850648bfe69f09f4ed0ccaf682cd2d8ce8a57e9fbd8c49dfe7f00fcffcfa9f894aabb938c7f48c29ffd71edffc8a5fc0871da2c08ff221dcf98d7d828085005f9d8387209f87b8948565ffe7fa15a7fdf801efd4968818efcbc7f904fddd99840f9fa6d79093033aeffaff0123fffde777fffab41dbdfbf5759ee2f905489df79f010dbce594f73ebeb2d20ec080d2a908bff6840020bdfaff0dc083804dfff9e802dcd3e716c0cec823ffb4d108ea828e9d05dbf7bfee12de85b4811da18584805cfbc08401a4eeb52fd8d0e0b40eb0cdbddbdc0a39b6888f01f8a5ec931cb1908df801b2cc808001fd81834a9d8ecda6ea0ea2b3bbdd8b11fe97d88201e7dde407bfffe1891ddf870e9b89f4ca018ce3878804beedb40007d4a1a9a70ea9dee9df990b85848086b9139bdf89800acca79f8907ea858018aff3eea00e87e09be4dd01a6daf3b00d0bcfc33fd6ead61089eeb8a804abeaa7caf60e83eeb897b01288fdd8f006a7c8fff1379796f9a7a001ceeea48231bfde9b060dcfa0d3b787039b9e8ad907b9bf9b1baff9bacdb1d8
def q118 : List Nat := eval% seedRows 128 0 v118 []
def v119 : Nat := 0x2fcea9de01ee8fd8a907fb6b8c8b014cc79fe7002d94bdaac77f849de002b580b71dd28c84824eeed106c2e79fcbf925e380adb817e0c885dedc28e9dddaa78b0bb1c3e10bc1a30003fcff0605fbf9df02929fede108e9ffd804fee152f5f4f81ffff503dfffc4800ff08d9fe10285c9dee902f2e9871786d4c9e9c60109f4b58f56a7c2ec02f08fdcb01ae1c3e3e30184f3a1aab9ed23ff89c9b018a9e2a413d7c68801aefbcfba15df94aae9a018d397c7992db085b594d5042bd3a881af0401acd0cdaf15cbb3858927dafeaca013fb88fdc79b5afdffb8c82abbd4fba54095bbaad3d111fdb0c822c9c29801a3e2b7fb001daadad3ff057cfac087050a8380c7977fd2a3d314c080ae89b111b8d297dacc14aba1f69c8a17e7faf3f909d4a78947e8ba8951bb96c6e5d00a88f7f1a801e1b45e85a806b988bf0101c3fec0af22d1c1bdc4a308ee9212ffacdbbaf04d9f99832d93a28054a4d5000195d3c6cf24f7cff056edc90988db0101ca8ea7a710ebdfd8c806c9fc8fc204cab8a5e003fdcb8e6ff0f4fe07b782aaa67ffd94e316bfd4e7c106e4fce4c23df597f901d7c5e903a088d9cdeb38e9f1cee308eec30f87fffddccc4cd2d2fd0191d1988955c783ee0d9186c001b1a9a1e014fb8798c00f959be89b17dcb2eba304e9f2ac880639b3e98699f76be8a9a001b7feb0d901bdb1af9312d7eb928bd015eaf99ed68819f58bba9901d9d7feba23d1a8c3f0798e989015d3bf11d8f0a9a6dc0148ffffff15faa2a08304f6fd9ea902d8f8bdce01ebeaa890076dbec08705adbf9eac7ffbd323bea0a024c0c9860bbbe19ceb0d013185a7af04d89cf9cd0fbab7b791138caeaa810011c6909a9bdf6cd0a0c80411b5a7bddf0e88ddd9890692ffe7860dddcabffd11b982e7840d9bafdb97ab0123fffdf88083bf
def q119 : List Nat := eval% seedRows 128 0 v119 []
def v120 : Nat := 0x1ffffff8608a080860e91c6bf0a019087007cdee7df36fffc9a03e0cd9934808d8d1fff820287ffdf830f9fff8269bbf1f901f98dd1011b8f8885b71cbdfcb3b901b9fd80b347feeef202bcffdd9d7abc8bf21b91c683f233fdd7ddf818dee34dfaa2b18a1da1858090897f9fe106b0d4917688e0a27b83f0960194c1a8fceff00ec498bebfe804e5e9c290980a84a580cc8a0001a898ce9f02b699b8e81d9cc7abfba303d29dc0820b8cc9a9d0059ce6c13c8cc1e6ab15dda6ec8ec902b0a5e9981cbdcfef8da024abe189cd17ec91cd904198fbfcef8803918131c9cdc5a2813be9d4a1b18b0bcaa09080010190f5bcff15a9e2fb1fc7a1c48809a99996aa0d81e5e1dc0188a787000982b4bee68711e9f9a5f68015bebaf7ea0016cba0d0af36e7f2a4e351d8c68ddc936be3c08a1aa3e1babff01d88c3d7902df0949fa7f853c1db3bead0f92c85fae8b30cdcc5c685880201918c859f01ced093cff80298d28beae908edddd4c0890966ffffff01029c80970219d68eb3f706d4e6b005b98481d409019abec08714dabcd2ee01d4b87ffad90480a1c2950cea88ce9802e6baaf03baa9e1b0e30415def5f7d9ef03cde9000199a5c08701fdfcdbae18969ecef1059becde8812f69be29833f6dbccb39028d9f48dd818cee09298fa0382a25fdde481047bfcdf012dd9f6bf1d818d8dd070bd8f8301bacfe08818d8bcc290996699bcea011caeb4c0ff62ffa08332b28fbf821cb9ecfd90830ea5c2908001e8affb041afffcd087428ad809a48ef3a011d2e6d8b018a5a0a2f9d81683a9b102e3d9d48c12c1a891ead017cdbdebf8800703cdbff7df02e08ad30312bffcaf04109ffdff33dffab80114bca193cf17cfdf86f43080b99501bffdfa8801a289e70362fff6df01bcfbb7ab031481c4d7ff01ce93b08071918dc10b97deb907b5f4e5a38902feffa0818a010d80808380ff5f9cff8e012fcffec1bfffff
def q120 : List Nat := eval% seedRows 128 0 v120 []
def v121 : Nat := 0x28fffe5c001de84afe2dec02c85a1818cd00468b4accf0ce3d9853bcbd7c02bc7d7b29ec233fc8dc28101fca6ee8107d3d9fceb0303efc2d7c75acdcbf2b18c0552d3fbfacf0699b8cce501aba1e2cbb8db29d7cabecaf230f3ad22b2c384e4b101ccd18cf08fb80190d6d673bdb102a6e1b90502a2d7038797d6db2798aeeb82940bf8b5e4991dfddbceedb52680c1b49cb00301bdffff45fc99cd0504839fffef03d3fcc6a037c0a3ba83010deda19ddf279d94800001c281cb9f2681c2e8dbf5028495e7910001c7d8ddef01988be02ae9d0d6ca0ff082b4fd04a4beed0fc7e8c5f60baaf8dba49067f8b5f3e0fc08c0d9e102f0f0cde93db9c1eec401848daf0df7cfe38d04e7cb8024e8a68c87f202c5b0c4982be9dcb2980cddf3b8d92b9f9aa8c4832d8ce6c2b205ffffc121e4a901dcd7fbf413bff090aa9810bfca97d98042eb98808b0406dbe882af17dcd31a8694bf8c23d4ebbed8050191fbdc8723b5ef88ebb601d9a0bd9a011fdc8baeb71e8acfcd880402a3ff1b85e09dd08649c0b6e7f823b2aea5b0802080f2f48c0ac5da9180ea002c98cacfef22f0edb5b0b324bf8102ad8fdf8101cea8e2e080023caee9eaf19701d79dfbb444d4b9a1d922b7b384c688049bfcd0e422c7d5a5e5d868aacaa9019ffef48b28ccd6b9a96a9e96d0469282d4b10467da93bebce73ce8ea88b3e22ac3acea64fe86d4f7d801818080854abffe9d77fffab301d2d2a69155ffc1006eeecfff0b9eff90890a30e6bfebef02b8be8e9004fcf486830110b7c08e808f020f8492888087016df7f087027fffff0950fff79f1aae80a4e60ad5bb7ff4b2c605809ccc901be3e294f902edf9deea02c0dce550fbd70302aefffa9f16f3a304f8fba30418ff8cb2870bb4e89f000195ba92e72ac1ada001fc808302bdfac0920601ffffdeff1f9bbece9d883e81be83fe02fcfbfe8e0285fc013fbcf39740c086c38cf9019cf99d0eea8af3f201f1ef869022a1868284003ebd93ffffffff
def q121 : List Nat := eval% seedRows 128 0 v121 []
def v122 : Nat := 0x2a980f89eb7eb1dfca9e1fcea1c81dfb1cab244f3fce2c906d5c51fe1f4f6a302e5a2c8e908a29ecdb79b31de83bdb8d93fa29bcea97afdc7018e86bff1169990f1910295e08905ecbefb0feddba7852c9797de8deb539ef4c5ca38b8c0b0e0d9059aebc18342a6958bfb10fcdedcc9fd39c6f9b8d9019bf29ab8998a469cbdca01b0b7b8db92d802c8bec08404a3d6d4825ec5e5e13fa2fb38b5a58698029397ed0281e2878e0146d4f187129fe0850592f1a98030cd94ee8938b9d6a5800194a1fd35efbcafe28a0005d38a8bff0db3feb0905beac1a9f101a2f6aed8b98a3b979db6f201a7bbca88098ff0050190ddeefdcdc70485b4f58425cd97e9c923dda6bc8b0da583f5fa068995ca9309bed784e20296ece2b945dd95f58020b8e9d4ffe411d585cb81880202b6f9c6f735c9dfbb8807ffa6fd810ea8db062a9bf9cba70482faf5e82fefda80e106e985a2bdfa2bd8ec8ef9e902b2c9c0801d8db3aab82084e48b0206b2fe879f00018395adecdf3f93ad8878c9f690acc009badaaa8c8a16f4f1a1e9db478ffce202c290acd000399ba3cfd729e3f2e6936eadafc0a15da0f89db8062feee8dcfeff0fa495c39028c4a4d08139c4aeecfed202a6a2c0800195e4c0efa8000388d58eff2fd987ba8b8e478fb1fcab068ab9f4b424a08ce7b5dd0101c0afdf018280b92ffffcf3cffd04c1c080e6017fffef9f59bff79931b6ab29edfed8c917d18fbfa00fb3d3dee609d29be2a00fffe08402b0bf918201a6c0aeb002fab6edc814acbffdb9b31aec8487fdde5aa6fbf97dfffa930302dcbfe9ff0af28f03d197e901c1a0849657e4c09bf05fa087fa01fff0880303da9cfb97029dd789800dd187aa80f137b0aacf80032fc2d3e2ec8f51d1a1f4c4f865efff8a01b0cff3f422e7fedc010b97fee703feb9dec801dde5e4e802f2efdba404afb8efd250b0f3a1820294beb9aa05f982812dded4b180825ca2f9edb8c89a
def q122 : List Nat := eval% seedRows 128 0 v122 []
def v123 : Nat := 0x77a09ffe0593eebd0302dd84876b85e70702faa2ccb70ce0a3118eeca3d1019ffeb490830207b8c087ff0280fbda8106f68bd2e81c8fbbf4b79b0282a6aee4909a02ec9fe7b301aefff4a4079cbdc4a00382b5cfe402c7ddf906a28cb0a2488bb8e0815ebfbbe7f803d88682d158addad5885ae8b4abc4b001c09e93ccc071edabacc80493a2bac1869a28b0e1e4f9b12fe383909fb801b59cbde2e5a85682a59cdcd60281f8c0a4849002b8ee99dbe950f1c9c5c68b0186f08880800003dd85d5a0bf8701d6c3badfc0a340c7f502fffceb030f02b280839602fffcdb0f8498a701d1c7ed079eb583ae56a9d4d0d803e994e88c37f1a1c7a10687bff6c00990bba6e92f9491ebc12483c39eb2f927c2b6aea4a002b7b19cd160d9e784ad0196e5c391c662b69fc7a58a0183b4d3c3c8c102b58086b902f3f68c01a28afe8c82ca12ed83fbda08869bf9e9078890faf4018a95facdaa47caded4c2aa0203b5ffc9a704ccc7f49a01b7ecbae4a003b78fcaf146d9eeb5910403b6b7db87004cbbfcd1872aeaad01469cfdd4c2ef04408ff6eda70447f6e2b3ff029fb48901919aca97d844b5f4a235fcfab9b4f047a9bdc4db9815928183a3fe47aea7b2d88012ad838649a5b3ba904693e8f1d2f234a687bff08645fc8fc0d4d0018fe4aecab1448a9bc8f7cb01d0a5d288b9ba7ac98f98ca83018d96ca8101c9f895d8ac8b000194aff1af1ce7c886d20382fec08641f7f4f805859dbaed2283ee8103fc81825c93e49da9000281fffdaf0196b9b49140c2afdb19e5c2d5e821e580efa9fc30b3e2b7011cfbbcda9b970305829880870102a5dfddff59fff1fb0721fffebf01d5838b7dddf09dd60861ffb39f37db90cbc30495e4d9a83fbca897bc8a037f8483ff0403fdee888f21dfbcc301819bfacab6ba54f4dc81a803fcc6da2999ff013d8bf18ff98f0203e1f7c0ff01fde7df8a0ea39dd6f9042bfcfd8cc73c90bf9bc07dbdf4e302f2bfeaa13d808bf8868101cdbfa501edd0c48001f687e49e7b83f09ff0a7db
def q123 : List Nat := eval% seedRows 128 0 v123 []
def v124 : Nat := 0x36f4d0c8a801e69389b9fb018dcecdc493b30312e8fffedf03f79fb88248dffde00bc1b382a101c4f791c58830848f041896cea3e70104c8e5e09f019fd4f3b3f542aca8018db6ba9de0018dde9b98868b10909289e606e592c08102a986f2caafd1018cedc5efe9e806c8e6d89001dfcf82ead004a39bd681018cd2c2cbc08e63b6e0e08268d1e4efbbe6029fe7d8b880018bf8c78fba9808fdd6baa8018bcba186ae98039bd6e7d689c901c4ba930187af81ffc1b43ebdffd23404838487b7fdd00ca4b882b10fa7bffed803088fff01e88be3e3e001fc8c8dd001b8f6bffed9558bd0cd047dbd81c4808700048494e2ff0aebe2e0d90490948cad01f4fdee8cb30408c9d0e2d77cffa8b1c5850405f9ffa0e70ab0cf0301ea9480ff87027fc1dcaf0fc2f90602fcb684870494c69f0188f9d4a08d0281bac08fc2d00198ccb3e8cc05edddc08127fdd9f9a979f685b8f7b1048f818090030490fedef7020ebfff8703a4b0b2890004b28faf8703ceadc0d908bbe2c0a205e7fec0820facaf8101ddafe19f9a06f6bddba9d97386aab5bb910897e0808019f9ad870304d289baf3a7f7098c99b0910575849183a58f0101a5cee1f8df73e1acf1baa064c7a2e8a402e0969103dd97ee56f8989feb9c0bf2bcaaa8028983b390f7bb01a8b3acccdc70f6d998eeb903b58f878ac3fa7ff8dfc08603b5a5b3ec01ffb7f8886cba8ac9c08e0dd0b99ba271afbffce001e2b290aca310ec9be302c6e08d9c99de02a1c2a3a680aa02efd8f6ddf16499f4b6db920883cebcc601badab1dda36affdafa03fef6aabc7b9487ddda2df4fb02cfb8f91da2810a039bff039bef909365b8fea8c3f90501d1c7909c99df76e9cba0da3cb18f61c4b7ff95d20074bac2baff65a8d7b9e4ea7383dfaef098038ea0f901c18ca8b0950999d4eded0401a989d3f8b3bf02c29fd5a201c4c3909ae25087d7afd6d80ebaa080a8a40702ffffbfef1ffff502dffffd50fda0d4936ae095f4f9079ff1868001ffdfe18475df87a10d80e2c45eaafd999aa305a9c5c3070280fffc8f047c8083ff070df2ff8701f38cf58001bebff684809088
def q124 : List Nat := eval% seedRows 128 0 v124 []
def v125 : Nat := 0xdce91bac70adef4a108d7b9c4c2bea50a91c68beda28b02e297f1a18117d8aeaec37c83f7d0d9c90bf1f880b8830173f5f7ffc0870718809fffff010888deffe703f79fc0a201d3ffe2eadb07f7fed9a902a997fbd28306f8c1979b14ccb1db01fbe7dfbb96ed0487f89885bb8603d8abd0b990018093d5b2cff87487ceffb8fb01fffefa04f080c0900707c0870180a6089cf6bad517acfcbc883fc1f7e101df8cd1d5e001e497f182a00cd7e0a9a20237978dd08f03e8a1b0bef81f9efcfd8001efd1989ea5e209a49a99bfca98748ec4a3ffb87781de82c4d003b7beb8cfe00ed7f49ba104e5eeceb1bfc102ca9b87e8ddb808c5fec7c4aee801d2b6fa97a00128eb92828701bbd6adbc940283b3c2c0e954fec0b3b3c9007fd6f1e7d6c703bef9f3e3a809d3a888d1978906aff881f00101ce93aeb88087078eb50168c7fbe701b3b1a0a2b101daefcca6c825c88e8c8901cab1c89ef6a20284eaecbd8513db9a88e00691c08a0204e7f4ddc89aff01f7fb8da6f91d8dfff987e901a8c7efdbf6ae0101eb83b4bbe3ff02d1e7fbf801c48cace0948a05eae4cae20391b8aebfb902c7acf5bae1db0406d49fd2989f02038097f88f04bea8b70f85e887fb0605faff97ff76fff9f80dfff5f202ecfa80fca102b8e0cd0680b3c2fd09859bf4fa0ca6cb0efafe9a8251ac84f6eaf90109c9fad3abb708fbcac08061dffba0ad800dbae4dbe112a1da8a8202e0a0bec4fe10a3bf3ff38905f9f3dcb604fabfed9804bd81958bedf214a29ea9ca5bfff85692ff97d7a563cfd4acc8e808a997afe4e08014c3fde08301fe85cbb48101adf386ceeb8302a6ddaaa9920496b68e95b6f00483faa085c2b102108fa9d2af01f7d8bf9690011898abffff0314ebe7968701a6cdc8f6a8a0029a8abde2a3069889f3d791ad019fc6b68399ed019ded9396f4a3028fabdaded698020dd79fffbf0cd28080eb0601a7fe9fff11fffde0820191c1ee8bf140b395d39242a3d696a86d99cd9ae84884f39d89d14f86b998eaa604a4bff2fceb0103cba5f9fbfeef029987a50293c5c2b6f602c3e8c2cec9c002a69ff2ee8e8089
def q125 : List Nat := eval% seedRows 128 0 v125 []
def v126 : Nat := 0x7f9fbf5a6eb01e896868fcfde3efff7e005b1ff90b803e3adf190ec03e4c091f08b063ffeff17ffcec08503d8dfc0808001f1a29ba5a803f28dee969be02fd09ffffe088fe3b7e081b004bff49b1d83fac8f106a08083fee4028287df9ddee901e7b8a0e1e48100019082c08f0207ebc2fcd4f730bb82db913a8f8bd08a0fc880efbaf003d7f0afc6828d12c896fd938db303cfd9b5a6d4cb09f1c6feeca003cf83b1d484e201a7a1b8b0a301edb0d2e7e10ef6fca002dc80a6d09de90205be9ee3b705d0c183cfc878e1ad08a0befcc9e78a0de5efda82e0b804ffcf9d03b9d1a9b3a7c10dd8f9fe831cbce0d9010787a5bbd7e703aee581caaaa101abb1c1a0bb0a9b84b6dcb9aa05e7a28c82800985ef85e481d008c5e88080039c97aabbbed013a7fec08202e8e8a39bb00ea5a2cf0ceceab6bb15dfc09cf303a0a6a4e0930399d2aed1eb9809cfe9a4c9c5820bf7f196e80392eff0ffeba1018f8d8efb06dac381c1f1b006818ca506a2eedd8b84059cbecea1b3a306feff8fe8049edd95dfc8019e96eed18031d7fccec116a79eb2890202e9d7cebcb701bb88cb01a6ffd2bda2e101cfced786f4ae1ffffffc840fcfd0bbfc37c805d0aa80a7d902aab0f51de2e6cdc918c59970d5fc97d38802f7a4a5dab88205928cb48d93fa0b9dfbd38105d0f2da888047bbb8c7f901b0b3daa9c2980fb3d4c38f91f105c0cf8784889905d4e0dce0e4f801108fd580af05ccb1bcfaa902d2a3bec3c4b0052ad580ead701bffd96d90887f48b81eb8209f4c18711c5c2c295f3d302bbe9f1b8c78a01edb7acb3cdfa02b0fc80a49ea03edac4ebf8028fb8a7b68901b1eced8b88007da88082ff0cbfe3800106abc09d8702affca093a8800386ca8ce4e001f892e68d8101cbcbe6a004f2f8bacd99fc02a7b1eff69fe804dbdb8ee6c102a6bcb5deace005fb91abd802de898eafbeda02b2dbbde9b108d0e0d6db029df5a006db938a01e69dd2c7c0019a86e3ebaaa20184a5dc8bcba3000dd7fec0870feaa99d0303ab8385e6e734febf99991ef1a1eee4049ff6ee8da93294dce18801ffb99395f60989848ffab18905b2c5829eab02929db2a294b803ecb6bc99aad004a9cfeed9bffda8
def q126 : List Nat := eval% seedRows 128 0 v126 []
def v127 : Nat := 0x1cd0adffa0880ffec0c0ae033881bdffdf0783bccb17dfffb1bffe031880cffd8705dff690fbf2890688e8dd94d0cb24909eb9e1a0c607afd6e59ae80bb7d5a8dd89942cc7dbb0814dd7da8acab08a049495b0b4e016d4b4f88de8c90adecdf8d2d6d120b5c191a7f88112fce7f8a295f805ece1df3ceaf1d6a4eda9119790c784c8e009d0e2e0b1f0801cebbf97b0b8880126d0bfef9f14a4c08fdfccea04098be3d0dff7df0ffef4faaca007f9aa87de8009a28fe0a2825b9e92b98a098091cdebb0f467eff9011bbfac8d82899f17fdb588a8a09029f5ca911fd68ab2d202f6f5cad830fcc8f5ab22e5d08ab8b8810b8c9ff928ca9cd2bd8f8401b18db3b6f907eeaea28e8e8a4ea2d8f10401819efbef870fbee1848efa012ffd9e828f07ef8fe1e28096010ff08083f70fd09ffffc8937d781dd538283b713a0ad0502a1df2fd0bddda206c5b9cf1090b1a0ec82b40107dfe19ed3fedf031e80fbfff70001a081f78f0984dd005fccf9dce70006df91cb85d707e287bb96d207d0bdb98294813dfc811fdfc383817b83f38d81258ffbd2f1cfe8050ee6b6bbff870790a497da8ff914b094eec6a37da4b9e4d4a10bdf9e95ecf6e1079e808482c48509a994dbf5b4841889ab09c693bd23c2f686c88322adfab5bdb3c656cf86a3d11ba19fed89b7e106d0aee7bbb5900bbc9daedcf88306b7b2dfe083830be98084a308c0af8398e60495f0fecf830ff6c8fde34afffdcad2738f89b7e6b126c9fb96e405b7d8fee4cbc914bcfdaa9bc3fa0589ad9ecd808e07abcefeb9e3f9005fe6df0ad5ccab9dabba05ffebd480ca824880dfffeb08e3d1f6ae830398adf7c28a02e483d2928ff9038fffe5888c8112ed95eb8807e59ea4b98e820a9aced7c6db8045e0999ff10005e7ca8184bfbf3297ffc0e1dcd109f1bd84e48820f5d1a7d8609ebafc800004f7c1eb88af05aabcc99ad4b540c4fea1ebfef0002fe7b280e70880cca0820105b4d784fc8713a2ba9098e1d909d2cda8c2e10ecebca2bbd1f00312a09dc9df07eddee4c88033a8f701129fdbb88f000685dea3e49704bde8cbcbffe90dd3dc89b38ba808b7e89cc8ee0107d7f398dca1ef04b8a5afc69de325c79a9dc2acb00001d0bdfaef0ec0bfc49502a49fbffefb05e8ff8cedc462b6c1e4c802fbf9f5eff801f49480bca0880883ffbffeffc089
def q127 : List Nat := eval% seedRows 128 0 v127 []
def v128 : Nat := 0x2d8ffd4e5a2ceca52ac9f8ce7b1e305b5a9ac83999d8002b4fd80808507a1abfd8081019282d5c38085059db6d3f792004ca1f9f8ccb087038a9cd48f85f8f40048c9cbb398e887018b9bb793c3a103e3f4a4b6c9f5d816c9e1af0045efd1f6f694bf049491eaaba9ced37af88084c5b13f839c87fbf9d03ee895e3b08040c0f0d098e18c339db70193b8cb0101c0fa8789e3eeff079ede8088a2a5830998a8f72086e9d08437b19bedd6cbf901a3cfa8bf8cab880190e0ecf5ae88a1029bf7cd33c0e3ddbb90803181a301a6fef3a8e4e832d68c8cd0dc84038c888089d6b9fb01bffbdff5e081d40189a1f8e3f0b007efa98efac7a095011983a79d9df726cecce0acb2e80ee1a48301c4b8a1d7b8e0cc01a0ba93fed00224eab3d3cebf8707e99ed5f7e842a2f7b4ad9d25a3afbdf5bd23d3bda4a7e2d001abc7a3b0dcf4c002cfb9df87caeeb820ab8dd3f0a58011eca481fc8d4ecfffbd021fc2fbfeee8c87488c8d023ba3b1cff5870140f0b3f6bfff8f0112e3d181e7b71ebed1a88698c816edaf047c80efdeff24dcc6fee18101dfeab11adcd282bd851ccbc3eff6fc1ea2fd99f7908801b1f58ff3c7f8ea01ffbca080fa87986d9debfa90d88148cedefacda5b067e6fffad402c580d7e7a019dfeffea88ce043c1d7f3d0821999a1c08cc4816698fff88d3290d8eb981ec6dabff8e8024d81f4cfbb939f1f80cdc2a4e035f09093d7e78018aadf8d1affff90d08418c1efcd889cfe2a938b82f994860ffd8080910290e0818086002e8fa0bdbbff01f089c3a48317ccfff5fea480318ec1bff8fb47d191c1b482e85d8283809001d48ad68ae642f1aef5a201e0a8efcfcda2e818a8b955d3a8afcc9edc3ae6b086d8d6d4018798a3f991eba001e082b4fcc91f93ee8b809275c8b0d3c082b012dcf5f982a1dc11f9c5d2ee9c890236df9ff091e3ff01dafd80808140b5eb848511d6cfa99f801ed0fd81aeb8c822f8869f9381e901858cdbe087bccc01cac599f0eb0ff6c4ba86d19c01d8bad31889eaefc4fc07b69590b79001b9989def035ffebec0870fdfbfc0c1c4851fdf82808e0220bfa0fdfdf720a0add6f3c1d016ddbbccc0c00ce18ce7020fb896abfdffff0fb0fec1bdfff84aa1edaccfbfde01018eb4f4948fbdb736de9f9783018cdacfffe01ffffbfef1040ea1d381c70dbfd487cff29029b8f38081dcd023fddbc6be90b20cf1d4b4d0b7e913bba30be7a0ba94f90af4cbfc800cfeeab284800effe1b1dc800cefde88acf08126b6d2dfdf80827b91b8eb0327a6c09893988718aa92aafffbb88c
def q128 : List Nat := eval% seedRows 128 0 v128 []
def v129 : Nat := 0x4dfc087c5bdbfe8f3e801b3ff94a0f294a134a6abd3bae2c580801d9a8884ebc9d2ac882499d398e18ad6eff824e0eed5dfed8c8c04f3f5b0e1c3fa01f2c782d6c0f98f8002cdbabd82fe8ef0e1019ec0c699e0f884a003bcb69ca782d8cc9c03a4c8bdc196afafe80380dff3fd808217ff9cffac82848207f7ff80e19f80ec801e81a1bdfc9089019899e0e78186a3fb03c0baaf0fe7f8def1e8b802a7c391bbe9a8e3d13bf3d5d2b9a2f3db019edffb8582c09c9b01c5ae93f79ce084893bd7f1dd04aab4f3ddcbec3ccec5e4c0b1ab9b539fd1bbac90f5800fb0deddbe8f8607efeee1a1c1fd881881a2af80baf2fc0ecfb6fdb0fd8007d0aeb98194908401cddaf5a084a1dc880ac4e2dffdfea8880047fffffffff70c8097bfaff08065bcf38fb0c4f9e409c4989ba2a5b4b93aacbc9af8c980e80284829a8cf390f112e3b5d10cc29f89b1e9c6fa07d2af86a2ad9c04c7eeddf19ddc80128eaacfa1d6f7f807cfef80d7c6fc8929d29ec385c283e007d5df908288a247ffac9e808103ffcfc8d391bf810bf880fcb0cab18107febb9dc48f822487bad7c1e283805285b519ac9df4c483d88a32c484b4dceaa68105fa8081effbfe01a3a68b86b2b3f00ad6fdf0fcbab7f31bffe0e4a69396fd02d89ff4d5e081a00887f5cb809c808118a2f4d5e6ddb0b11181c5aa98a6d28123fbae809ffffcd81fdfe080818301ffdff88080848123dbfee1bc8604888be3b3fbb9aa03efd8fa8be2cad93687f5cec2c0bc861be085ebbf8257e79be995a0db67fcfe90879ca811f3fa80808204bffffac4abfdfe049d93b39f95f214d4b8e4a381e2c20ae797a3b3aaf3fb0198c292b377c1e89b07b081c4b082bde34dffe5ef91dc820694a783428bf298f0c98c01028084a7f5daff7ffdcc8201c5f9f8dcd5850190b7ee9febbb810cd884f6d48df3f2010393ef9fecb18c972cacc2f0ff830181e7af9bd0808103fff6e0828a16e9f9b17fe4fdebe083800102fe8d8bc3ceb5df09dbe9ad95a1048898cd9bb08277ec87b2c89e8905c8c0bf9f90838207f7dceca0fc9d9506c4d6cfde84b2f10001d2e7e6d4fc8766fa94bebd94800003ff01b5daff0302b2c9948d83bc8701d9a294f3e58083028c8ddacdd5bf827c86b4efc2cea3079ef8a9afe6dc9b01e3bdf9e096d7fa0888809ffed401abffeabfffc0808b
def q129 : List Nat := eval% seedRows 106 0 v129 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 128 256, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 256 384, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 384 512, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 512 640, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 640 768, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 768 896, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 896 1024, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 1024 1152, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 1152 1280, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 1280 1408, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 1408 1536, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 1536 1664, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 1664 1792, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 1792 1920, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 1920 2048, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 2048 2176, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 2176 2304, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 2304 2432, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 2432 2560, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 2560 2688, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 2688 2816, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 2816 2944, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 2944 3072, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 3072 3200, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 3200 3328, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 3328 3456, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 3456 3584, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 3584 3712, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 3712 3840, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 3840 3968, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 3968 4096, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j32 : JumpBook.Page := ⟨eval% tree ps 10 4096 4224, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j33 : JumpBook.Page := ⟨eval% tree ps 10 4224 4352, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j34 : JumpBook.Page := ⟨eval% tree ps 10 4352 4480, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j35 : JumpBook.Page := ⟨eval% tree ps 10 4480 4608, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j36 : JumpBook.Page := ⟨eval% tree ps 10 4608 4736, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j37 : JumpBook.Page := ⟨eval% tree ps 10 4736 4864, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j38 : JumpBook.Page := ⟨eval% tree ps 10 4864 4992, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j39 : JumpBook.Page := ⟨eval% tree ps 10 4992 5120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j40 : JumpBook.Page := ⟨eval% tree ps 10 5120 5248, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j41 : JumpBook.Page := ⟨eval% tree ps 10 5248 5376, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j42 : JumpBook.Page := ⟨eval% tree ps 10 5376 5504, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j43 : JumpBook.Page := ⟨eval% tree ps 10 5504 5632, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j44 : JumpBook.Page := ⟨eval% tree ps 10 5632 5760, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j45 : JumpBook.Page := ⟨eval% tree ps 10 5760 5888, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j46 : JumpBook.Page := ⟨eval% tree ps 10 5888 6016, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j47 : JumpBook.Page := ⟨eval% tree ps 10 6016 6144, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j48 : JumpBook.Page := ⟨eval% tree ps 10 6144 6272, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j49 : JumpBook.Page := ⟨eval% tree ps 10 6272 6400, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j50 : JumpBook.Page := ⟨eval% tree ps 10 6400 6528, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j51 : JumpBook.Page := ⟨eval% tree ps 10 6528 6656, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j52 : JumpBook.Page := ⟨eval% tree ps 10 6656 6784, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j53 : JumpBook.Page := ⟨eval% tree ps 10 6784 6912, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j54 : JumpBook.Page := ⟨eval% tree ps 10 6912 7040, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j55 : JumpBook.Page := ⟨eval% tree ps 10 7040 7168, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j56 : JumpBook.Page := ⟨eval% tree ps 10 7168 7296, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j57 : JumpBook.Page := ⟨eval% tree ps 10 7296 7424, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j58 : JumpBook.Page := ⟨eval% tree ps 10 7424 7552, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j59 : JumpBook.Page := ⟨eval% tree ps 10 7552 7680, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j60 : JumpBook.Page := ⟨eval% tree ps 10 7680 7808, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j61 : JumpBook.Page := ⟨eval% tree ps 10 7808 7936, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j62 : JumpBook.Page := ⟨eval% tree ps 10 7936 8064, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j63 : JumpBook.Page := ⟨eval% tree ps 10 8064 8171, by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 41473198463 ((.fork 985525663 ((.fork 65003713 ((.fork 7593721 ((.fork 792551 ((.fork 65983 (.leaf j0) (.leaf j1))) ((.fork 3047411 (.leaf j2) (.leaf j3))))) ((.fork 25357271 ((.fork 14712227 (.leaf j4) (.leaf j5))) ((.fork 40498517 (.leaf j6) (.leaf j7))))))) ((.fork 306151423 ((.fork 150964223 ((.fork 99543967 (.leaf j8) (.leaf j9))) ((.fork 215989153 (.leaf j10) (.leaf j11))))) ((.fork 597802511 ((.fork 405797527 (.leaf j12) (.leaf j13))) ((.fork 786235103 (.leaf j14) (.leaf j15))))))))) ((.fork 7062411071 ((.fork 2933460223 ((.fork 1687122113 ((.fork 1306107391 (.leaf j16) (.leaf j17))) ((.fork 2322071551 (.leaf j18) (.leaf j19))))) ((.fork 4680806687 ((.fork 3587198227 (.leaf j20) (.leaf j21))) ((.fork 5957934127 (.leaf j22) (.leaf j23))))))) ((.fork 17739448511 ((.fork 11022552031 ((.fork 8926575751 (.leaf j24) (.leaf j25))) ((.fork 13932403711 (.leaf j26) (.leaf j27))))) ((.fork 27647157247 ((.fork 21355315711 (.leaf j28) (.leaf j29))) ((.fork 34628173823 (.leaf j30) (.leaf j31))))))))))) ((.fork 1727446345087 ((.fork 277022752771 ((.fork 110582107771 ((.fork 74300637181 ((.fork 54865689607 (.leaf j32) (.leaf j33))) ((.fork 88177228823 (.leaf j34) (.leaf j35))))) ((.fork 176343171071 ((.fork 148615889711 (.leaf j36) (.leaf j37))) ((.fork 221146828807 (.leaf j38) (.leaf j39))))))) ((.fork 663490811831 ((.fork 428506473001 ((.fork 334362565631 (.leaf j40) (.leaf j41))) ((.fork 536734404607 (.leaf j42) (.leaf j43))))) ((.fork 1073469128063 ((.fork 842585337343 (.leaf j44) (.leaf j45))) ((.fork 1316776550587 (.leaf j46) (.leaf j47))))))))) ((.fork 22900404912127 ((.fork 5307911307263 ((.fork 3194870423551 ((.fork 2270541513223 (.leaf j48) (.leaf j49))) ((.fork 4035933278743 (.leaf j50) (.leaf j51))))) ((.fork 10533410433023 ((.fork 7523518132511 (.leaf j52) (.leaf j53))) ((.fork 14208852783847 (.leaf j54) (.leaf j55))))))) ((.fork 204482210320831 ((.fork 56168957149567 ((.fork 34905199476481 (.leaf j56) (.leaf j57))) ((.fork 104728347803647 (.leaf j58) (.leaf j59))))) ((.fork 1284089616539647 ((.fork 422209130594143 (.leaf j60) (.leaf j61))) ((.fork 7304591431434497 (.leaf j62) (.leaf j63))))))))))))

end Seed
def jump (p : ℕ) := Seed.jumps.get p
def hitPrime (z : ℕ) := z/32
def hitJump (z : ℕ) := z%32+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h),
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

theorem Dead.perm {N t : ℕ} {O O' : List ℕ} (h : Dead N t O) (pm : O.Perm O') : Dead N t O' := by
  intro R s
  apply h R
  have pe := pm.prod_eq
  exact ⟨s.primes, fun q hq => s.reserves q (pm.mem_iff.mp hq), fun q hq => s.free q (pm.mem_iff.mp hq),
    s.absent, s.floor, by rw [pe]; exact s.ledger, by rw [pe]; exact s.below, by rw [pe]; exact s.near⟩

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := (Seed.jumps.safe p).1
theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) : ¬ (2*j*p-1).Prime :=
  (Seed.jumps.safe p).2 j hj lt

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := listBudget s hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    refine ⟨?_,two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
    by_contra h
    rw [Finset.mem_union, List.mem_toFinset] at h
    rw [not_or] at h
    rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
    omega
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (rR : r ∈ R)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos rR, List.count_eq_zero_of_not_mem (fun h => s.free _ h rR)] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV' : V.card ≤ O.length := fiberCard f (fun p hp => bigR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
      have nr : f p ∉ R := fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1
      exact ⟨hr,h2,nr,List.mem_toFinset.mp ((Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left nr),
        (hf p).1⟩)
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    if kept.head? == some c then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

end BudgetWalk



deriving instance Lean.ToExpr for BudgetWalk.RowData
deriving instance Lean.ToExpr for BudgetWalk.RowTree

namespace BudgetWalk.Literal
open Seed
def cells (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ × ℕ
  | 0, _, src, hs, fs => (src,hs,fs)
  | n+1, e, src, hs, fs =>
    let p := (w <<< e)-1
    let f := findHint p
    let v := match f with
      | some d => (d,src)
      | none => word 12 src
    let hs := if v.1==0 then (32*p+(jump p-1))::hs else hs
    cells w n (e+1) v.2 hs (fs+(v.1 <<< (40*(e-1))))
def rows : ℕ → ℕ → ℕ → List RowData
  | 0, _, _ => []
  | n+1, last, src =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (k,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (src,hs,fs) := cells w k 1 src [] 0
    ⟨w,k,hs,fs⟩ :: rows n w src
def balance : ℕ → ℕ → List RowData → RowTree × List RowData
  | 0,_,xs => (.x,xs)
  | depth+1,n,xs =>
    if n=0 then (.x,xs) else
      let (l,xs) := balance depth (n/2) xs
      match xs with
      | [] => (.x,[])
      | r::tail =>
        let (h,tail) := balance depth (n-1-n/2) tail
        (.n r l h,tail)

def page (n data : ℕ) : RowTree := (balance (n.log2+2) n (rows n 0 data)).1

inductive Index where
  | leaf (t : GoodTree)
  | fork (bound : ℕ) (l h : Index)

def Index.seek (w : ℕ) : Index → RowData
  | .leaf t => t.tree.seek w
  | .fork bound l h => if w < bound then l.seek w else h.seek w

theorem Index.valid (w : ℕ) : ∀ t : Index, (t.seek w).valid = true
  | .leaf t => t.tree.seek_valid w t.valid
  | .fork b l h => by
    simp only [Index.seek]; split <;> first | exact Index.valid w l | exact Index.valid w h



set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a0 : GoodTree := ⟨eval% page 128 Seed.v0, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 128 Seed.v1, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 128 Seed.v2, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 128 Seed.v3, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 128 Seed.v4, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 128 Seed.v5, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 128 Seed.v6, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 128 Seed.v7, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 128 Seed.v8, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 128 Seed.v9, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 128 Seed.v10, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 128 Seed.v11, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 128 Seed.v12, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 128 Seed.v13, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 128 Seed.v14, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 128 Seed.v15, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 128 Seed.v16, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 128 Seed.v17, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 128 Seed.v18, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 128 Seed.v19, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 128 Seed.v20, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 128 Seed.v21, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 128 Seed.v22, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 128 Seed.v23, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 128 Seed.v24, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 128 Seed.v25, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 128 Seed.v26, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 128 Seed.v27, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 128 Seed.v28, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 128 Seed.v29, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 128 Seed.v30, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 128 Seed.v31, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 128 Seed.v32, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 128 Seed.v33, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 128 Seed.v34, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 128 Seed.v35, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 128 Seed.v36, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 128 Seed.v37, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 128 Seed.v38, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 128 Seed.v39, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 128 Seed.v40, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 128 Seed.v41, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 128 Seed.v42, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 128 Seed.v43, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 128 Seed.v44, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 128 Seed.v45, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 128 Seed.v46, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 128 Seed.v47, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 128 Seed.v48, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 128 Seed.v49, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 128 Seed.v50, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 128 Seed.v51, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 128 Seed.v52, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 128 Seed.v53, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 128 Seed.v54, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 128 Seed.v55, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 128 Seed.v56, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 128 Seed.v57, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 128 Seed.v58, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 128 Seed.v59, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 128 Seed.v60, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 128 Seed.v61, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 128 Seed.v62, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 128 Seed.v63, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 128 Seed.v64, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 128 Seed.v65, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 128 Seed.v66, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 128 Seed.v67, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 128 Seed.v68, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a69 : GoodTree := ⟨eval% page 128 Seed.v69, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a70 : GoodTree := ⟨eval% page 128 Seed.v70, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a71 : GoodTree := ⟨eval% page 128 Seed.v71, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a72 : GoodTree := ⟨eval% page 128 Seed.v72, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a73 : GoodTree := ⟨eval% page 128 Seed.v73, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a74 : GoodTree := ⟨eval% page 128 Seed.v74, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a75 : GoodTree := ⟨eval% page 128 Seed.v75, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a76 : GoodTree := ⟨eval% page 128 Seed.v76, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a77 : GoodTree := ⟨eval% page 128 Seed.v77, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a78 : GoodTree := ⟨eval% page 128 Seed.v78, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a79 : GoodTree := ⟨eval% page 128 Seed.v79, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a80 : GoodTree := ⟨eval% page 128 Seed.v80, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a81 : GoodTree := ⟨eval% page 128 Seed.v81, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a82 : GoodTree := ⟨eval% page 128 Seed.v82, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a83 : GoodTree := ⟨eval% page 128 Seed.v83, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a84 : GoodTree := ⟨eval% page 128 Seed.v84, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a85 : GoodTree := ⟨eval% page 128 Seed.v85, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a86 : GoodTree := ⟨eval% page 128 Seed.v86, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a87 : GoodTree := ⟨eval% page 128 Seed.v87, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a88 : GoodTree := ⟨eval% page 128 Seed.v88, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a89 : GoodTree := ⟨eval% page 128 Seed.v89, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a90 : GoodTree := ⟨eval% page 128 Seed.v90, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a91 : GoodTree := ⟨eval% page 128 Seed.v91, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a92 : GoodTree := ⟨eval% page 128 Seed.v92, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a93 : GoodTree := ⟨eval% page 128 Seed.v93, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a94 : GoodTree := ⟨eval% page 128 Seed.v94, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a95 : GoodTree := ⟨eval% page 128 Seed.v95, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a96 : GoodTree := ⟨eval% page 128 Seed.v96, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a97 : GoodTree := ⟨eval% page 128 Seed.v97, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a98 : GoodTree := ⟨eval% page 128 Seed.v98, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a99 : GoodTree := ⟨eval% page 128 Seed.v99, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a100 : GoodTree := ⟨eval% page 128 Seed.v100, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a101 : GoodTree := ⟨eval% page 128 Seed.v101, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a102 : GoodTree := ⟨eval% page 128 Seed.v102, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a103 : GoodTree := ⟨eval% page 128 Seed.v103, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a104 : GoodTree := ⟨eval% page 128 Seed.v104, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a105 : GoodTree := ⟨eval% page 128 Seed.v105, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a106 : GoodTree := ⟨eval% page 128 Seed.v106, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a107 : GoodTree := ⟨eval% page 128 Seed.v107, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a108 : GoodTree := ⟨eval% page 128 Seed.v108, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a109 : GoodTree := ⟨eval% page 128 Seed.v109, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a110 : GoodTree := ⟨eval% page 128 Seed.v110, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a111 : GoodTree := ⟨eval% page 128 Seed.v111, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a112 : GoodTree := ⟨eval% page 128 Seed.v112, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a113 : GoodTree := ⟨eval% page 128 Seed.v113, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a114 : GoodTree := ⟨eval% page 128 Seed.v114, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a115 : GoodTree := ⟨eval% page 128 Seed.v115, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a116 : GoodTree := ⟨eval% page 128 Seed.v116, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a117 : GoodTree := ⟨eval% page 128 Seed.v117, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a118 : GoodTree := ⟨eval% page 128 Seed.v118, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a119 : GoodTree := ⟨eval% page 128 Seed.v119, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a120 : GoodTree := ⟨eval% page 128 Seed.v120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a121 : GoodTree := ⟨eval% page 128 Seed.v121, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a122 : GoodTree := ⟨eval% page 128 Seed.v122, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a123 : GoodTree := ⟨eval% page 128 Seed.v123, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a124 : GoodTree := ⟨eval% page 128 Seed.v124, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a125 : GoodTree := ⟨eval% page 128 Seed.v125, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a126 : GoodTree := ⟨eval% page 128 Seed.v126, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a127 : GoodTree := ⟨eval% page 128 Seed.v127, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a128 : GoodTree := ⟨eval% page 128 Seed.v128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a129 : GoodTree := ⟨eval% page 106 Seed.v129, by decide +kernel⟩
def ix : Index := (.fork 14694149703 ((.fork 421782497 ((.fork 38268623 ((.fork 4820349 ((.fork 786431 ((.fork 118647 ((.fork 18429 (.leaf a0) (.leaf a1))) ((.fork 383891 (.leaf a2) (.leaf a3))))) ((.fork 2285193 ((.fork 1345471 (.leaf a4) (.leaf a5))) ((.fork 3145937 (.leaf a6) (.leaf a7))))))) ((.fork 15398809 ((.fork 9341291 ((.fork 6897497 (.leaf a8) (.leaf a9))) ((.fork 12187463 (.leaf a10) (.leaf a11))))) ((.fork 25100287 ((.fork 19617789 (.leaf a12) (.leaf a13))) ((.fork 30985069 (.leaf a14) (.leaf a15))))))))) ((.fork 146242813 ((.fork 75497251 ((.fork 54423251 ((.fork 48557893 (.leaf a16) (.leaf a17))) ((.fork 65007651 (.leaf a18) (.leaf a19))))) ((.fork 102031123 ((.fork 89456641 (.leaf a20) (.leaf a21))) ((.fork 117706101 (.leaf a22) (.leaf a23))))))) ((.fork 246358137 ((.fork 195033983 ((.fork 161141543 (.leaf a24) (.leaf a25))) ((.fork 217340533 (.leaf a26) (.leaf a27))))) ((.fork 323944063 ((.fork 296595569 (.leaf a28) (.leaf a29))) ((.fork 389990407 (.leaf a30) (.leaf a31))))))))))) ((.fork 2510906353 ((.fork 1170203807 ((.fork 733318991 ((.fork 562375327 ((.fork 476662819 (.leaf a32) (.leaf a33))) ((.fork 622864261 (.leaf a34) (.leaf a35))))) ((.fork 915113911 ((.fork 811497591 (.leaf a36) (.leaf a37))) ((.fork 993190207 (.leaf a38) (.leaf a39))))))) ((.fork 1727947673 ((.fork 1397610073 ((.fork 1255529109 (.leaf a40) (.leaf a41))) ((.fork 1604452351 (.leaf a42) (.leaf a43))))) ((.fork 2096243679 ((.fork 1894539487 (.leaf a44) (.leaf a45))) ((.fork 2372890111 (.leaf a46) (.leaf a47))))))))) ((.fork 5912585457 ((.fork 3818231839 ((.fork 3195458051 ((.fork 2841605831 (.leaf a48) (.leaf a49))) ((.fork 3455893801 (.leaf a50) (.leaf a51))))) ((.fork 4782018347 ((.fork 4192830219 (.leaf a52) (.leaf a53))) ((.fork 5143528447 (.leaf a54) (.leaf a55))))))) ((.fork 8589393921 ((.fork 6965673089 ((.fork 6441639871 (.leaf a56) (.leaf a57))) ((.fork 7715065753 (.leaf a58) (.leaf a59))))) ((.fork 10367052287 ((.fork 9588303713 (.leaf a60) (.leaf a61))) ((.fork 12479963071 (.leaf a62) ((.fork 13286772607 (.leaf a63) (.leaf a64))))))))))))))) ((.fork 488767861429 ((.fork 87490707071 ((.fork 37152968191 ((.fork 23465771297 ((.fork 18978486199 ((.fork 16641884037 (.leaf a65) (.leaf a66))) ((.fork 20245481579 (.leaf a67) (.leaf a68))))) ((.fork 29159886281 ((.fork 25970932209 (.leaf a69) (.leaf a70))) ((.fork 31781856991 (.leaf a71) (.leaf a72))))))) ((.fork 55722701669 ((.fork 43743651513 ((.fork 39860326659 (.leaf a73) (.leaf a74))) ((.fork 51017131747 (.leaf a75) (.leaf a76))))) ((.fork 74300637181 ((.fork 63563665133 (.leaf a77) (.leaf a78))) ((.fork 79726102913 (.leaf a79) (.leaf a80))))))))) ((.fork 206097632759 ((.fork 134159592661 ((.fork 109725085663 ((.fork 102273100889 (.leaf a81) (.leaf a82))) ((.fork 120531010433 (.leaf a83) (.leaf a84))))) ((.fork 162913589863 ((.fork 151829082241 (.leaf a85) (.leaf a86))) ((.fork 183240753109 (.leaf a87) (.leaf a88))))))) ((.fork 311063857537 ((.fork 252254796877 ((.fork 221956054087 (.leaf a89) (.leaf a90))) ((.fork 275580373571 (.leaf a91) (.leaf a92))))) ((.fork 399430330367 ((.fork 331783602987 (.leaf a93) (.leaf a94))) ((.fork 438888753151 (.leaf a95) (.leaf a96))))))))))) ((.fork 5266032174903 ((.fork 1477189044223 ((.fork 824531222657 ((.fork 628555648129 ((.fork 553960598101 (.leaf a97) (.leaf a98))) ((.fork 710046670849 (.leaf a99) (.leaf a100))))) ((.fork 1073276785621 ((.fork 933142392957 (.leaf a101) (.leaf a102))) ((.fork 1253852537467 (.leaf a103) (.leaf a104))))))) ((.fork 2633547969749 ((.fork 1950701727523 ((.fork 1684847234821 (.leaf a105) (.leaf a106))) ((.fork 2303474989099 (.leaf a107) (.leaf a108))))) ((.fork 3566426049881 ((.fork 3272353087361 (.leaf a109) (.leaf a110))) ((.fork 4397218863787 (.leaf a111) (.leaf a112))))))))) ((.fork 34347524554751 ((.fork 12780173665481 ((.fork 7581797373613 ((.fork 6596178811361 (.leaf a113) (.leaf a114))) ((.fork 9817683333121 (.leaf a115) (.leaf a116))))) ((.fork 19791140094007 ((.fork 15049345887003 (.leaf a117) (.leaf a118))) ((.fork 26182070697983 (.leaf a119) (.leaf a120))))))) ((.fork 161765207339009 ((.fork 67636616462971 ((.fork 50727652541571 (.leaf a121) (.leaf a122))) ((.fork 104728148050177 (.leaf a123) (.leaf a124))))) ((.fork 565146828930049 ((.fork 304357981945813 (.leaf a125) (.leaf a126))) ((.fork 1712018356689793 (.leaf a127) ((.fork 12103331656630273 (.leaf a128) (.leaf a129))))))))))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal

/-! Subsets of reserves and their residual lists in the walk. -/
namespace BudgetWalk.Ambient

theorem picked : ∀ {O F : List ℕ} {w : ℕ}, (w,F) ∈ splits O →
    ∃ S : List ℕ, S.Sublist O ∧ S.prod = w ∧ S.length + F.length = O.length
  | [], F, w, sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    exact ⟨[],List.Sublist.slnil,by simp [sp.1],by simp [sp.2]⟩
  | c::cs,F,w,sp => by
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨S,sub.cons c,prod,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨c::S,sub.cons_cons c,by simp [prod],by simp only [List.length_cons]; omega⟩

/-- The reserves left after a split, removing one copy of each prime of `w` at a time. -/
def remains : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c::cs, w => if w%c=0 then remains cs (w/c) else c::remains cs w

theorem remains_prod : ∀ (O : List ℕ) (w : ℕ), (∀ q ∈ O, Nat.Prime q) → w ∣ O.prod →
    O.prod = w * (remains O w).prod
  | [], w, _, hw => by simp [remains, Nat.dvd_one.mp hw]
  | c::cs, w, pr, hw => by
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    rw [List.prod_cons] at hw ⊢
    by_cases hc : w%c=0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hc
      have hv : v ∣ cs.prod := Nat.dvd_of_mul_dvd_mul_left pc.pos hw
      rw [remains, if_pos hc, Nat.mul_div_cancel_left v pc.pos, remains_prod cs v ps hv]
      ring
    · have hc' : ¬ c ∣ w := fun h => hc (Nat.mod_eq_zero_of_dvd h)
      have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc').symm
      have hv : w ∣ cs.prod := cop.dvd_of_dvd_mul_left hw
      rw [remains, if_neg hc, List.prod_cons, remains_prod cs w ps hv]
      ring

theorem remains_sub : ∀ (O : List ℕ) (w : ℕ), (remains O w).Sublist O
  | [], _ => by simp [remains]
  | c::cs, w => by
    unfold remains
    split
    · exact (remains_sub cs _).cons c
    · exact (remains_sub cs w).cons_cons c

theorem rest {O F : List ℕ} {w : ℕ} (pr : ∀ q ∈ O, Nat.Prime q) (sp : (w,F) ∈ splits O) :
    (remains O w).Perm F := by
  obtain ⟨sub,eq⟩ := split_resources sp
  have opos : 0 < O.prod := List.prod_pos (fun q h => (pr q h).pos)
  have wpos : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at eq; omega)
  have same := remains_prod O w pr ⟨F.prod, eq⟩
  have pe : (remains O w).prod = F.prod := Nat.eq_of_mul_eq_mul_left wpos (same.symm.trans eq)
  have h1 := Nat.primeFactorsList_unique pe (fun q h => pr q ((remains_sub O w).subset h))
  have h2 := Nat.primeFactorsList_unique rfl (fun q h => pr q (sub.subset h))
  exact h1.trans h2.symm

end BudgetWalk.Ambient



/-! Intersecting freely chosen masks bounds the range required of every subproduct. -/
namespace BudgetWalk.Mask

def fold (tag : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m
  | m,q::qs => fold tag (m &&& tag q) qs

theorem bit (tag : ℕ → ℕ) (i : ℕ) : ∀ m S,
    (fold tag m S).testBit i = true ↔ m.testBit i = true ∧ ∀ q ∈ S,(tag q).testBit i = true
  | m,[] => by simp [fold]
  | m,q::qs => by
    rw [fold,bit tag i,Nat.testBit_and]
    simp only [Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    tauto

theorem smaller (tag : ℕ → ℕ) (m : ℕ) {S O : List ℕ} (sub : S ⊆ O) :
    fold tag m O ≤ fold tag m S := by
  apply Nat.le_of_testBit
  intro i b
  obtain ⟨start,all⟩ := (bit tag i m O).mp b
  exact (bit tag i m S).mpr ⟨start,fun q h => all q (sub h)⟩

theorem fold_le (tag : ℕ → ℕ) (m : ℕ) (S : List ℕ) : fold tag m S ≤ m :=
  Nat.le_of_testBit (fun i h => ((bit tag i m S).mp h).1)

namespace BitRank
def index (w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m =>
    let t := w*(2^k)
    if m < (1 <<< t) then index w k m else 2^k+index w k (m >>> t)

theorem bound (w : Nat) : ∀ k m,index w k m<2^k
  | 0,_ => by simp [index]
  | k+1,m => by
    simp only [index]; split
    · have := bound w k m; rw [Nat.pow_succ]; omega
    · have := bound w k (m >>> (w*2^k)); rw [Nat.pow_succ]; omega

theorem mono (w : Nat) : ∀ k,Monotone (index w k)
  | 0 => fun _ _ _ => le_rfl
  | k+1 => by
    intro a b le
    simp only [index]
    split <;> split
    · exact mono w k le
    · have := bound w k a; omega
    · omega
    · exact Nat.add_le_add_left (mono w k (by simp only [Nat.shiftRight_eq_div_pow];exact Nat.div_le_div_right le)) _
end BitRank

structure Levels where
  width : Nat
  count : Nat
  data : Nat
  deriving Lean.ToExpr
namespace Levels
def value (t : Levels) (i : Nat) := (t.data >>> (t.width*i)) % 2^t.width
def rank (t : Levels) (stride mask : Nat) := min (BitRank.index stride 8 mask) (t.count-1)
def quick (t : Levels) (stride mask : Nat) := if mask=0 then 0 else t.value (t.rank stride mask)
def sorted (t : Levels) := (List.range (t.count-1)).all (fun i => t.value i ≤ t.value (i+1))

theorem ascending {t : Levels} (h : t.sorted=true) {i j : Nat} (hij : i≤j) (hj : j≤t.count-1) :
    t.value i≤t.value j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have next := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      exact (ih (by omega) (by omega)).trans (of_decide_eq_true next)

theorem ordered {t : Levels} (h : t.sorted=true) (stride : Nat) {x y : Nat} (le : x≤y) :
    quick t stride x ≤ quick t stride y := by
  by_cases hx : x=0
  · simp [quick,hx]
  · have hy : y≠0 := by omega
    simp only [quick,hx,hy,if_false]
    apply ascending h _ (min_le_right _ _)
    have step := BitRank.mono stride 8 le
    unfold rank
    omega
end Levels

def Levels.cap (t : Levels) (m : Nat) := t.quick 80 m
theorem Levels.monotone (t : Levels) (h : t.sorted=true) : Monotone t.cap := fun _ _ le => Levels.ordered h 80 le

def scan (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | q::qs,d,m,n =>
    scan tag bound test qs d m n &&
    (let v := q*d
     let a := m &&& tag q
     if 2*v ≤ bound.cap a then test v a (n+1) && scan tag bound test qs v a (n+1) else true)

theorem scan_sound (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ {S U : List ℕ}, S.Sublist U → ∀ d m n, (∀ q ∈ S, 0<q) →
      test d m n = true → 2*(d*S.prod) ≤ bound.cap (fold tag m S) →
      scan tag bound test U d m n = true →
      test (d*S.prod) (fold tag m S) (n+S.length) = true := by
  intro S U sub
  induction sub with
  | slnil => intro d m n _ ok _ _; simpa [fold] using ok
  | cons q _ prev =>
    intro d m n pos first lim ok
    simp only [scan,Bool.and_eq_true] at ok
    exact prev d m n pos first lim ok.1
  | @cons_cons S U q _ prev =>
    intro d m n pos first lim ok
    simp only [fold,List.prod_cons,List.length_cons] at lim ⊢
    let m' := m &&& tag q
    have pst : ∀ v ∈ S, 0<v := fun v h => pos v (List.mem_cons_of_mem _ h)
    have spr : 0 < S.prod := by
      clear * - pst
      induction S with
      | nil => simp
      | cons z zs ih => exact Nat.mul_pos (pst _ (by simp)) (ih (fun v h => pst v (List.mem_cons_of_mem _ h)))
    have eq : d*(q*S.prod)=(q*d)*S.prod := by ring
    rw [eq] at lim ⊢
    have maxcap := bound.monotone hm (fold_le tag m' S)
    have le : 2*(q*d) ≤ bound.cap m' := calc
      _ ≤ 2*((q*d)*S.prod) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ spr)
      _ ≤ _ := lim.trans maxcap
    simp only [scan,Bool.and_eq_true] at ok
    have yes := ok.2
    change (if 2*(q*d) ≤ bound.cap m' then test (q*d) m' (n+1) && scan tag bound test U (q*d) m' (n+1) else true)=true at yes
    rw [if_pos le] at yes
    simp only [Bool.and_eq_true] at yes
    have got := prev (q*d) m' (n+1) pst yes.1 lim yes.2
    simpa only [m',Nat.add_right_comm n 1 S.length,Nat.add_assoc] using got

end BudgetWalk.Mask



/-! Prune a sorted reserve suffix at the first product above the current bound. -/
namespace BudgetWalk.Mask

def fast (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_,_ => true
  | q::qs,d,m,n,cap =>
    let v := q*d
    if cap < 2*v then true else
      fast tag bound test qs d m n cap &&
      (let a := m &&& tag q
       let h := bound.cap a
       if 2*v ≤ h then test v a (n+1) && fast tag bound test qs v a (n+1) h else true)

theorem skip (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true)
    (d m n : ℕ) : ∀ U, (∀ q ∈ U,bound.cap m < 2*(q*d)) → scan tag bound test U d m n = true
  | [],_ => rfl
  | q::qs,h => by
    have sm := bound.monotone hm (Nat.and_le_left (n:=m) (m:=tag q))
    have fail : ¬ 2*(q*d) ≤ bound.cap (m &&& tag q) := by have := h q (by simp); omega
    simp only [scan,if_neg fail,Bool.and_true]
    exact skip tag bound test hm d m n qs (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem fast_eq (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ U d m n, U.Pairwise (· ≤ ·) →
      fast tag bound test U d m n (bound.cap m) = scan tag bound test U d m n
  | [],_,_,_,_ => rfl
  | q::qs,d,m,n,sort => by
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    by_cases high : bound.cap m < 2*(q*d)
    · rw [skip tag bound test hm d m n (q::qs)]
      · simp [fast,high]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact high
        · exact high.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (first _ h)))
    · simp only [fast,if_neg high,scan,fast_eq tag bound test hm qs d m n tail]
      split
      · rw [fast_eq tag bound test hm qs _ _ _ tail]
      · rfl

end BudgetWalk.Mask


namespace BudgetWalk.Ambient
open Mask
structure Key where
  N : ℕ
  t : ℕ
  O : List ℕ
  deriving Lean.ToExpr

def children (U : ℕ) : List Entry → ℕ → ℕ → List Entry
  | [],_,_ => []
  | e::es,X,Y =>
    let a := X*(e.j*e.p-1)
    let b := Y*(e.j*(e.p+1))
    let tail := children U es a b
    if e.p < U ∧ a ≤ b then e::tail else tail

def highTree (a : Array (ℕ × ℕ)) (_depth _lo _hi : ℕ) : Levels := Id.run do
  let hs := (a.extract 1 a.size).map Prod.snd
  let w := (hs.foldl max 0).log2+1
  return ⟨w,hs.size,hs.foldr (fun v z => v+(z <<< w)) 0⟩

def products (H : ℕ) (O : List ℕ) : List (ℕ × ℕ) := O.foldl (fun ds q =>
  ds ++ ds.filterMap (fun x => if 2*q*x.1 ≤ H then some (q*x.1,x.2+1) else none)) [(1,0)]

end BudgetWalk.Ambient



/-! Additive integer upper bounds for the deficit of a product. -/
namespace BudgetWalk.Loss

def scale : Nat := 2^56

theorem compose {Q a b A B f F : Nat} (lb : b≤a)
    (x : Q*a ≤ Q*b+a*f) (y : Q*A ≤ Q*B+A*F) :
    Q*(a*A) ≤ Q*(b*B)+(a*A)*(f+F) := by
  calc
    Q*(a*A) = (Q*a)*A := by ring
    _ ≤ (Q*b+a*f)*A := Nat.mul_le_mul_right _ x
    _ = b*(Q*A)+a*A*f := by ring
    _ ≤ b*(Q*B+A*F)+a*A*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ y) _
    _ = Q*(b*B)+b*(A*F)+a*A*f := by ring
    _ ≤ Q*(b*B)+a*(A*F)+a*A*f :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _) _
    _ = Q*(b*B)+(a*A)*(f+F) := by ring

def up (j p : Nat) := j*(p+1)
def down (j p : Nat) := j*p-1
def fee (j p : Nat) := scale*(j+1)/up j p+1
def bigFee (e H : Nat) := scale*(2*e+4)/(H+1)+1

theorem row (j p : Nat) (hj : 1 ≤ j) (hp : 2 ≤ p) :
    scale*up j p ≤ scale*down j p+up j p*fee j p := by
  have pos : 0 < up j p := Nat.mul_pos (by omega) (by omega)
  have cost := Nat.lt_mul_div_succ (scale*(j+1)) pos
  have posp := Nat.mul_pos (show 0<j by omega) (show 0<p by omega)
  have split : up j p = down j p+(j+1) := by
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega
  calc
    scale*up j p = scale*down j p+scale*(j+1) := by rw [split,Nat.mul_add]
    _ ≤ scale*down j p+up j p*fee j p := Nat.add_le_add_left (Nat.le_of_lt cost) _

theorem combineList (next : Nat → Nat) (fees : Nat → Nat)
    (h : ∀ p,2≤p → scale * up (next p) p ≤ scale * down (next p) p + up (next p) p * fees p) :
    ∀ xs : List Nat, (∀q ∈ xs, 2≤q) →
      scale*(xs.map (fun p => up (next p) p)).prod ≤
      scale*(xs.map (fun p => down (next p) p)).prod+
        (xs.map (fun p => up (next p) p)).prod*(xs.map fees).sum
  | [],_ => by simp
  | p::ps,pr => by
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    apply compose _ (h p (pr p (by simp))) (combineList next fees h ps (fun q h => pr q (by simp [h])))
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega

theorem conclude {Q c b u l f : Nat} (pos : 0<u)
    (canReach : c*l ≤ b*u) (loss : Q*u ≤ Q*l+u*f) : Q*c ≤ Q*b+c*f := by
  apply Nat.le_of_mul_le_mul_right (c:=u) _ pos
  calc
    Q*c*u = c*(Q*u) := by ring
    _ ≤ c*(Q*l+u*f) := Nat.mul_le_mul_left _ loss
    _ = Q*(c*l)+c*u*f := by ring
    _ ≤ Q*(b*u)+c*u*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ canReach) _
    _ = (Q*b+c*f)*u := by ring

end BudgetWalk.Loss



/-! The loss certificate uses only integer products and the checked chain bounds. -/
namespace BudgetWalk.Loss

theorem big (e H : Nat) (high : 5 ≤ H) :
    scale*(H+1)^(e+1) ≤ scale*((H-1)^e*(H-3))+(H+1)^(e+1)*bigFee e H := by
  have a : H-3+4=H+1 := by omega
  have b : H-3+2=H-1 := by omega
  have h := tail_loss (H-3) e
  rw [a,b] at h
  have f := Nat.le_of_lt (Nat.lt_mul_div_succ (scale*(2*e+4)) (by omega : 0<H+1))
  calc
    _ ≤ scale*((H-1)^e*(H-3)+(2*e+4)*(H+1)^e) := Nat.mul_le_mul_left _ h
    _ = scale*((H-1)^e*(H-3)) + (scale*(2*e+4))*(H+1)^e := by ring
    _ ≤ scale*((H-1)^e*(H-3)) + ((H+1)*bigFee e H)*(H+1)^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
    _ = _ := by rw [pow_succ]; ring

theorem additive {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    scale*(2^256*A) ≤ scale*((2^256+1)*B) +
      (2^256*A)*(bigFee O.length H+(qs.map (fun p => fee (jump p) p)).sum) := by
  have reach := reach_numbers s high qs cp cover
  let U := (qs.map (fun p => up (jump p) p)).prod
  let D := (qs.map (fun p => down (jump p) p)).prod
  have all := combineList jump (fun p => fee (jump p) p) (fun p hp => row _ _ (jump_pos p) hp) qs cp
  have bigU : (H-1)^O.length*(H-3) ≤ (H+1)^(O.length+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have price := compose bigU (big O.length H high) all
  have posU : 0<U := List.prod_pos (fun v hv => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos (by have := jump_pos p; omega) (by omega))
  apply conclude (u:=(H+1)^(O.length+1)*U) (l:=(H-1)^O.length*(H-3)*D)
    (Nat.mul_pos (Nat.pow_pos (by omega)) posU) _ price
  simpa only [U,D,up,down,Nat.mul_assoc] using reach

end BudgetWalk.Loss



/-! A packed prefix sum performs independent, carry-free integer sums in many states. -/
namespace BudgetWalk.Lanes

def base : Nat := 2^80
def spread : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2 + base * spread n (m/2)

def packed (n : Nat) (xs : List (Nat × Nat)) := (xs.map (fun x => spread n x.1*x.2)).sum
def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
def lane (i : Nat) (xs : List (Nat × Nat)) :=
  (xs.map (fun x => if x.1.testBit i then x.2 else 0)).sum
def advance (xs : List (Nat × Nat)) := xs.map (fun x => (x.1/2,x.2))
def digit (data i : Nat) := (data >>> (80*i))%base

theorem lane_le (i : Nat) : ∀ xs, lane i xs ≤ total xs
  | [] => by simp [lane,total]
  | x::xs => by
    simp only [lane,total,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (lane_le i xs)
    split <;> omega

theorem step (n : Nat) : ∀ xs, packed (n+1) xs = lane 0 xs + base*packed n (advance xs)
  | [] => by simp [packed,lane,advance]
  | (m,v)::xs => by
    change (m%2+base*spread n (m/2))*v+packed (n+1) xs =
      ((if m.testBit 0 then v else 0)+lane 0 xs)+base*(spread n (m/2)*v+packed n (advance xs))
    rw [step n xs]
    have value : (if m.testBit 0 then v else 0) = (m%2)*v := by
      cases bit : m.testBit 0 with
      | false =>
        have odd := Nat.mod_two_eq_one_iff_testBit_zero (x:=m)
        simp [bit] at odd
        simp [odd]
      | true =>
        have odd := (Nat.mod_two_eq_one_iff_testBit_zero (x:=m)).mpr bit
        simp [odd]
    rw [value]; ring

theorem total_advance (xs) : total (advance xs)=total xs := by
  simp [total,advance,List.map_map,Function.comp_def]

theorem lane_advance (i : Nat) (xs) : lane i (advance xs)=lane (i+1) xs := by
  simp only [lane,advance,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show x.1/2=x.1 >>> 1 by rw [Nat.shiftRight_eq_div_pow]]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem digit_succ (d i : Nat) : digit d (i+1) = digit (d/base) i := by
  simp only [digit,Nat.shiftRight_eq_div_pow,base,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(80*i))]

theorem extracted : ∀ n i xs, i<n → total xs < base → digit (packed n xs) i=lane i xs
  | 0,_,_,lt,_ => by omega
  | n+1,0,xs,_,small => by
    rw [step]
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((lane_le 0 xs).trans_lt small)
  | n+1,i+1,xs,lt,small => by
    rw [digit_succ,step,Nat.add_mul_div_left _ _ (by decide : 0<base)]
    rw [Nat.div_eq_of_lt ((lane_le 0 xs).trans_lt small),Nat.zero_add]
    rw [extracted n i (advance xs) (by omega) (by rwa [total_advance]),lane_advance]

end BudgetWalk.Lanes



/-! A sparse state mask is already in the correct base for carry-free fee sums. -/
namespace BudgetWalk.Lanes
def basis : Nat → Nat
  | 0 => 0
  | n+1 => 1+base*basis n

def compress : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+2*compress n (m/base)

theorem sparseDigits {n m : Nat} (h : (m &&& basis (n+1))=m) :
    m%base=m%2 ∧ ((m/base) &&& basis n)=m/base := by
  have low := congrArg (fun v : Nat => v%base) h
  simp only [basis,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left] at low
  have one : 1%2^80=1 := by decide
  have two : 2 ∣ base := by decide
  rw [one,Nat.and_one_is_mod] at low
  have hi := congrArg (fun v : Nat => v >>> 80) h
  rw [Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow] at hi
  change m/base &&& ((1+base*basis n)/base)=m/base at hi
  have v : 0<base := by decide
  rw [Nat.add_mul_div_left _ _ v,show 1/base=0 by decide,Nat.zero_add] at hi
  change m%base%2=m%base at low
  rw [Nat.mod_mod_of_dvd _ two] at low
  exact ⟨low.symm,hi⟩

theorem recovers : ∀ n m, (m &&& basis n)=m → spread n (compress n m)=m
  | 0,m,h => by simpa [basis,spread,compress] using h
  | n+1,m,h => by
    obtain ⟨lo,hi⟩ := sparseDigits h
    have small := Nat.mod_lt m (by decide : 0<2)
    simp only [compress,spread,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add,recovers n _ hi,←lo,Nat.mod_add_div]

theorem compressedBit : ∀ n m i, i<n → (compress n m).testBit i=m.testBit (80*i)
  | 0,_,_,lt => by omega
  | n+1,m,0,_ => by
    rw [Nat.mul_zero,compress]
    apply Bool.eq_iff_iff.mpr
    rw [←Nat.mod_two_eq_one_iff_testBit_zero,←Nat.mod_two_eq_one_iff_testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  | n+1,m,i+1,lt => by
    rw [compress,←Nat.testBit_div_two]
    have small := Nat.mod_lt m (by decide : 0<2)
    rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt small,Nat.zero_add]
    rw [compressedBit n _ i (by omega),show m/base=m >>> 80 by rw [Nat.shiftRight_eq_div_pow]; rfl,Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm]

end BudgetWalk.Lanes


namespace BudgetWalk.Lanes

structure Charge where
  p : Nat
  mask : Nat
  value : Nat
  w : Nat := 1
  j : Nat := 1
  i : Nat := 0
  deriving DecidableEq, Lean.ToExpr

def Charge.pair (a : Charge) := (a.mask,a.value)
end BudgetWalk.Lanes



/-! Each sparse prefix contains both the number and the cost of the active rows. -/
namespace BudgetWalk.Prices
open Lanes Loss

def radix : Nat := 65536
def token (fee : Nat) := 1+radix*fee
def stamped (i : Nat) (xs : List Charge) := xs.filter (fun a => a.mask.testBit (80*i))
def totalValue (xs : List Charge) := (xs.map Charge.value).sum

def compact (n : Nat) (xs : List Charge) :=
  xs.map (fun x => (compress n x.mask,x.value))

theorem replaceMask (n : Nat) (xs : List Charge) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask) :
    (xs.map (fun x => x.mask*x.value)).sum=packed n (compact n xs) := by
  simp only [packed,compact,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [recovers n x.mask (ok x hx)])

theorem activeValue (n i : Nat) (idx : i<n) : ∀ xs, lane i (compact n xs) = totalValue (stamped i xs)
  | [] => rfl
  | a::xs => by
    change (if (compress n a.mask).testBit i then a.value else 0)+lane i (compact n xs)=_
    rw [compressedBit n _ i idx,activeValue n i idx xs]
    simp only [stamped,List.filter_cons]
    split <;> simp_all [totalValue]

theorem exactDigit (n i : Nat) (xs : List Charge) (idx : i<n) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask)
    (small : totalValue xs < base) :
    digit ((xs.map (fun x => x.mask*x.value)).sum) i=totalValue (stamped i xs) := by
  rw [replaceMask n xs ok,extracted n i _ idx,activeValue n i idx]
  simpa [total,compact,totalValue,List.map_map,Function.comp_def] using small

theorem splitToken (xs : List Charge) (fee : Charge → Nat)
    (correct : ∀ a ∈ xs,a.value=token (fee a)) :
    totalValue xs=xs.length+radix*(xs.map fee).sum := by
  induction xs with
  | nil => simp [totalValue]
  | cons a xs ih =>
    change a.value+totalValue xs=_ 
    rw [correct a (by simp),ih (fun b hb => correct _ (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons,List.map_cons,List.sum_cons,token,Nat.mul_add]
    omega

def before (k : Nat) (xs : List Charge) := xs.filter (fun a => a.p<k)
def window (l h : Nat) (xs : List Charge) := xs.filter (fun a => decide (l≤a.p ∧ a.p<h))

theorem splitWindow (l h i : Nat) (lh : l≤h) : ∀ xs,
    totalValue (stamped i (before h xs)) =
    totalValue (stamped i (before l xs))+totalValue (stamped i (window l h xs))
  | [] => rfl
  | a::xs => by
    have ih := splitWindow l h i lh xs
    by_cases bit : a.mask.testBit (80*i)
    all_goals by_cases low : a.p < l
    all_goals by_cases high : a.p < h
    all_goals simp_all [before,window,stamped,totalValue,List.filter_cons,Bool.and_eq_true,Nat.not_le,Nat.not_lt]
    all_goals omega

end BudgetWalk.Prices


/-! Certified sparse prefix queries over sorted candidate primes. -/
namespace BudgetWalk.Book
open Lanes Prices
inductive Prefix where
  | nil
  | node (a : Charge) (sum : Nat) (left right : Prefix)
  deriving Lean.ToExpr

def Prefix.items : Prefix → List Charge
  | .nil => []
  | .node a _ l r => l.items ++ a :: r.items

def Prefix.ok (n lo hi : Nat) : Prefix → Bool
  | .nil => true
  | .node a _ l r => decide (lo ≤ a.p ∧ a.p < hi) && l.ok n lo a.p && r.ok n (a.p+1) hi

def cost (n : Nat) (xs : List Charge) := (xs.map (fun a => a.mask*a.value)).sum

def Prefix.read (n k : Nat) (t : Prefix) := cost n (t.items.filter (fun a => a.p<k))

theorem bounds {n lo hi : Nat} : ∀ t : Prefix, t.ok n lo hi=true →
    ∀ a ∈ t.items, lo ≤ a.p ∧ a.p < hi
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,ok,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · have b := bounds l ok.1.2 a left
      exact ⟨b.1,b.2.trans ok.1.1.2⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact ok.1.1
      · have b := bounds r ok.2 a right
        exact ⟨ok.1.1.1.trans ((Nat.le_succ _).trans b.1),b.2⟩

theorem prefixValue {n lo hi k : Nat} (t : Prefix) (_ : t.ok n lo hi=true) :
    t.read n k=cost n (t.items.filter (fun a => a.p<k)) := rfl

theorem price_order {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → t.items.Pairwise (fun a b => a.p≤b.p)
  | .nil,_ => by simp [Prefix.items]
  | .node x _ l r,yes => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    apply List.pairwise_append.mpr
    refine ⟨price_order l yes.1.2,List.pairwise_cons.mpr ⟨?_,price_order r yes.2⟩,?_⟩
    · intro a ha
      exact (Nat.le_succ _).trans (bounds r yes.2 _ ha).1
    · intro a ha b hb
      have left := (bounds l yes.1.2 a ha).2
      rcases List.mem_cons.mp hb with rfl | rest
      · exact left.le
      · have right := (bounds r yes.2 _ rest).1
        omega

def Prefix.find (p : Nat) : Prefix → Option Charge
  | .nil => none
  | .node x _ l r => if p<x.p then l.find p else if x.p<p then r.find p else some x

theorem find_mem {p : Nat} {x : Charge} : ∀ t : Prefix,t.find p=some x → x ∈ t.items
  | .nil,h => by simp [Prefix.find] at h
  | .node a v l r,h => by
    simp only [Prefix.find] at h
    simp only [Prefix.items,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (find_mem l h)
    split at h
    · exact Or.inr (Or.inr (find_mem r h))
    · exact Or.inr (Or.inl (Option.some.inj h).symm)

theorem found {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → ∀ a ∈ t.items,t.find a.p=some a
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,yes,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    simp only [Prefix.find]
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · exact (if_pos (bounds l yes.1.2 a left).2).trans (found l yes.1.2 a left)
    rcases List.mem_cons.mp right with rfl | right
    · simp
    · have le := (bounds r yes.2 a right).1
      rw [if_neg (by omega),if_pos (by omega)]
      exact found r yes.2 a right

theorem total_sub {xs ys : List Charge} (sub : xs.Sublist ys) : totalValue xs ≤ totalValue ys := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _
  
theorem prefixDigit {n lo hi i : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (k : Nat) :
    digit (t.read n k) i=totalValue (stamped i (before k t.items)) := by
  rw [prefixValue t yes]
  apply exactDigit n i _ idx
  · intro x hx
    exact mask x (List.mem_filter.mp hx).1
  · exact (total_sub List.filter_sublist).trans_lt small

theorem windowValue {n lo hi i l h : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (lim : l≤h) :
    digit (t.read n h) i-digit (t.read n l) i=totalValue (stamped i (window l h t.items)) := by
  rw [prefixDigit t yes idx mask small,prefixDigit t yes idx mask small,splitWindow l h i lim]
  omega
end BudgetWalk.Book



/-! The two fields of a range certificate give its precise number of entries and its additive cost. -/
namespace BudgetWalk.Book
open Lanes Prices Loss
def active (i l h : Nat) (t : Prefix) := stamped i (window l h t.items)
def reading (n i l h : Nat) (t : Prefix) := digit (t.read n h) i-digit (t.read n l) i
def chargeFee (x : Charge) := fee x.j x.p

theorem active_sub (i l h : Nat) (t : Prefix) : (active i l h t).Sublist t.items :=
  List.filter_sublist.trans List.filter_sublist

theorem membership {i l h : Nat} {t : Prefix} {x : Charge} :
    x ∈ active i l h t ↔ x ∈ t.items ∧ l≤x.p ∧ x.p<h ∧ x.mask.testBit (80*i)=true := by
  simp only [active,stamped,window,List.mem_filter,decide_eq_true_eq]; tauto

theorem fields {n lo hi i l h : Nat} {t : Prefix} (ok : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base)
    (count : t.items.length < radix) (costs : ∀ x ∈ t.items,x.value=token (chargeFee x)) (lim : l≤h) :
    reading n i l h t % radix=(active i l h t).length ∧
    reading n i l h t / radix=((active i l h t).map chargeFee).sum := by
  have size := (active_sub i l h t).length_le.trans_lt count
  have val := windowValue t ok idx mask small lim
  change reading n i l h t=totalValue (active i l h t) at val
  rw [splitToken _ chargeFee (fun x hx => costs x ((active_sub i l h t).subset hx))] at val
  rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt size,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem covers_by_count {picks : List Nat} {xs : List Charge} (distinct : picks.Nodup)
    (cover : ∀ q ∈ picks,∃ x ∈ xs,x.p=q) (size : xs.length ≤ picks.length) :
    ∀ x ∈ xs,x.p ∈ picks := by
  have sub : picks.Subperm (xs.map Charge.p) := distinct.subperm (fun q h => by
    obtain ⟨x,hx,eq⟩ := cover _ h
    exact List.mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨cs,perm,rest⟩ := sub
  have eqLen := perm.length_eq
  have equal : cs=xs.map Charge.p := rest.eq_of_length_le (by simpa using (show xs.length ≤ cs.length by omega))
  intro x hx
  rw [equal] at perm
  exact perm.mem_iff.mp (List.mem_map_of_mem hx)

end BudgetWalk.Book


/-! Every eligible true prime occurs in the certified price book with the required charge and successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices
def permits (tree : Book.Prefix) (m p w j i : ℕ) : Bool :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && a.i==i && a.j==j && (m &&& a.mask == m)

theorem permits_sound {tree : Book.Prefix} {m p w j i b : ℕ} (ok : permits tree m p w j i=true)
    (bit : m.testBit b=true) :
    ∃ x ∈ tree.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=j ∧ x.mask.testBit b=true := by
  unfold permits at ok
  split at ok
  · contradiction
  · rename_i x found
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have eq := congrArg (fun v : Nat => v.testBit b) ok.2
    simp only [Nat.testBit_and,bit,Bool.true_and] at eq
    exact ⟨x,Book.find_mem tree found,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,eq⟩
def allowed (tree : Book.Prefix) (m p w j : ℕ) :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && (w <<< a.i)==p+1 && a.j==j && (m &&& a.mask == m)

theorem permits_of {tree : Book.Prefix} {m p w j i : ℕ} (wp : 0<w) (shape : p+1=2^i*w)
    (yes : allowed tree m p w j=true) : permits tree m p w j i=true := by
  unfold allowed at yes
  unfold permits
  cases result : tree.find p with
  | none => simp [result] at yes
  | some a =>
    simp only [result,Bool.and_eq_true,beq_iff_eq] at yes ⊢
    obtain ⟨⟨⟨⟨hp,hw⟩,pw⟩,hj⟩,mask⟩ := yes
    have eq : 2^a.i*w=2^i*w := by simpa [Nat.shiftLeft_eq,Nat.mul_comm] using pw.trans shape
    have identical := Nat.eq_of_mul_eq_mul_right wp eq
    have ex := congrArg Nat.log2 identical
    simp only [Nat.log2_two_pow] at ex
    exact ⟨⟨⟨⟨hp,hw⟩,ex⟩,hj⟩,mask⟩
def rowOK (pool : ℕ → RowData) (tree : Book.Prefix) (low : ℕ) (levels : Levels)
    (w m n : ℕ) : Bool :=
  let r := pool w
  let H := levels.cap m
  (r.w==w) && decide (H < 2^(r.k+1)*w) && r.hits.all fun z =>
    let p := hitPrime z
    decide (p<low ∨ H≤p ∨ (p≤547 ∧ p∈fixed)) || allowed tree m p w (hitJump z)

theorem rowOK_sound {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {low w m n i p : ℕ} {levels : Levels}
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : Nat.Prime p) (lo : low ≤ p)
    (hi : p < levels.cap m) (nf : p ∉ fixed) (ok : rowOK pool tree low levels w m n = true) :
    permits tree m p w (jump p) i = true := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨tag,cap⟩,hits⟩ := ok
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have small : j < (pool w).k := by
    by_contra! h
    have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (pool w).k+1 ≤ j+1))
    omega
  have e : 2^j*(2*(pool w).w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
  have val := valid w
  simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
  have mem := verifyRow_sound (pool w).k (2*(pool w).w) (pool w).cert j small val.1 (e ▸ pr)
  rw [e] at mem
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mem
  have h := hits z hz
  have wp : 0 < w := by
    by_contra! h
    have hw : w=0 := by omega
    rw [hw,Nat.mul_zero] at eq
    omega
  apply permits_of wp eq
  simpa only [hp,val.2 z hz,not_lt.mpr lo,not_le.mpr hi,nf,and_false,or_self,decide_false,Bool.false_or] using h


theorem mask_cover {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {U O F : List ℕ} {w p i low start H b : ℕ} {levels : Levels} {tag : ℕ → ℕ}
    (hm : levels.sorted=true)
    (base : rowOK pool tree low levels 1 start 0 = true)
    (all : scan tag levels (rowOK pool tree low levels) U 1 start 0 = true)
    (sub : O.Subperm U) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  obtain ⟨V,perm,subV⟩ := hs.subperm.trans sub
  have sv : V ⊆ O := fun q h => hs.subset (perm.mem_iff.mp h)
  have pc := levels.monotone hm (smaller tag start sv)
  have value : V.prod=w := perm.prod_eq.trans prod
  have two := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at two
  have bound : 2*(1*V.prod) ≤ levels.cap (fold tag start V) := by rw [one_mul,value]; omega
  have ok := scan_sound tag levels _ hm subV 1 start 0 (fun q h => positive q (sv h)) base bound all
  have length : V.length=O.length-F.length := by have := perm.length_eq; omega
  simp only [one_mul,zero_add,value,length] at ok
  have hit := rowOK_sound valid ip eq pr lo (hi.trans_le (limit.trans pc)) nf ok
  obtain ⟨b0,bo⟩ := (bit tag b start O).mp bitOn
  have ba := (bit tag b start V).mpr ⟨b0, fun q h => bo q (sv h)⟩
  exact permits_sound hit ba

end BudgetWalk.Market



/-! Joint registration of the price book, the dyadic domain, and the per-state readouts. -/
namespace BudgetWalk.Mask
inductive Names where
  | nil
  | node (q mask : Nat) (left right : Names)
  deriving Lean.ToExpr

def Names.get (q : Nat) : Names → Nat
  | .nil => 0
  | .node p m l r => if q<p then l.get q else if p<q then r.get q else m

def Names.keys : Names → List Nat
  | .nil => []
  | .node p _ l r => l.keys++p::r.keys

theorem Names.present {q i : Nat} : ∀ ns : Names,(ns.get q).testBit i=true → q ∈ ns.keys
  | .nil,h => by simp [get] at h
  | .node p m l r,h => by
    simp only [get] at h
    simp only [keys,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (l.present h)
    split at h
    · exact Or.inr (Or.inr (r.present h))
    · exact Or.inr (Or.inl (by omega))

theorem Names.covered (ns : Names) {m i : Nat} {O : List Nat} (h : (fold (fun q => ns.get q) m O).testBit i=true) :
    O ⊆ ns.keys := fun q hq => ns.present (((bit _ _ _ _).mp h).2 q hq)

end BudgetWalk.Mask

namespace BudgetWalk.Book.Sweep
open Lanes Prices
structure Event where
  stop : Nat
  lane : Nat
  amount : Nat

def cash (xs : List Charge) := (xs.map (fun x => x.mask*x.value)).sum
def price (k : Nat) (xs : List Charge) := cash (xs.filter (fun a => a.p<k))
def strict {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)
theorem strict_eq {α : Type} (v : Nat) (f : Nat → α) : strict v f=f v := by cases v <;> rfl

def test (e : Event) (low acc : Nat) := decide (low≤e.stop) && e.amount==digit acc e.lane

def check (query : Nat → Event) : Nat → List Nat → List Charge → Nat → Nat → Bool
  | _,[],_,_,_ => true
  | 0,_::_,_,_,_ => false
  | k+1,i::is,[],low,acc => test (query i) low acc && check query k is [] low acc
  | k+1,i::is,a::as,low,acc =>
    if (query i).stop≤a.p then
      test (query i) low acc && check query k is (a::as) low acc
    else strict (acc+a.mask*a.value) (fun cost => check query k (i::is) as (max low (a.p+1)) cost)

theorem correct (query : Nat → Event) : ∀ fuel ids xs low acc,
    xs.Pairwise (fun a b => a.p≤b.p) → check query fuel ids xs low acc=true →
    ∀ i∈ids,low≤(query i).stop ∧ (query i).amount=digit (acc+price (query i).stop xs) (query i).lane := by
  intro fuel
  induction fuel with
  | zero =>
    intro ids xs low acc _ yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js => simp [check] at yes
  | succ fuel ih =>
    intro ids xs low acc order yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js =>
      cases xs with
      | nil =>
        simp only [check,Bool.and_eq_true] at yes
        rcases List.mem_cons.mp mem with rfl | tail
        · simpa [test,price,cash] using yes.1
        · exact ih _ _ low acc (by simp) yes.2 i tail
      | cons a as =>
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
        simp only [check,strict_eq] at yes
        split at yes
        · rename_i small
          simp only [Bool.and_eq_true] at yes
          obtain ⟨passed,next⟩ := yes
          rcases List.mem_cons.mp mem with rfl | tail
          · have empty : ((a::as).filter (fun x => x.p < (query i).stop))=[] := List.filter_eq_nil_iff.mpr (by
              intro x hx
              have lb : a.p≤x.p := (List.mem_cons.mp hx).elim (fun eq => eq ▸ le_rfl) (first _)
              simp [not_lt.mpr (small.trans lb)])
            simpa [price,empty,cash,test] using passed
          · exact ih _ _ low acc order next i tail
        · have h := ih _ _ (max low (a.p+1)) (acc+a.mask*a.value) sorted yes i mem
          have lt : a.p<(query i).stop := by have := h.1; omega
          have pl : price (query i).stop (a::as)=a.mask*a.value+price (query i).stop as := by
            simp [price,cash,List.filter_cons,lt]
          -- The lower end of the current scan interval is itself checked against the next atom.
          exact ⟨by omega,by simpa only [pl,Nat.add_assoc] using h.2⟩
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Book.Sweep
open Lanes
structure Packet where
  cuts : Nat
  amounts : Nat
  order : List Nat
  deriving Lean.ToExpr

def slot (z i : Nat) := (z >>> (96*i)) % (2^96)
def Packet.query (t : Packet) (i : Nat) : Event := ⟨slot t.cuts i,i/3,slot t.amounts i⟩
def marks : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| marks is

theorem marked {i : Nat} : ∀ ids : List Nat,(marks ids).testBit i=true → i∈ids
  | [],h => by simp [marks] at h
  | j::js,h => by
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · simp_all
    · exact List.mem_cons_of_mem _ (marked js h)

def Packet.ok (p : Packet) (n : Nat) (xs : List Charge) : Bool :=
  let seen := marks p.order
  (List.range (3*n)).all (fun i => seen.testBit i) &&
    check p.query (p.order.length+xs.length+1) p.order xs 0 0

theorem Packet.sound {p : Packet} {n : Nat} {xs : List Charge}
    (sorted : xs.Pairwise (fun a b => a.p≤b.p)) (ok : p.ok n xs=true) {i : Nat} (hi : i<3*n) :
    slot p.amounts i = Lanes.digit (price (slot p.cuts i) xs) (i/3) := by
  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok
  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))
  simpa [Packet.query] using (correct _ _ _ _ _ _ sorted ok.2 i mem).2
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Market.LinearBoard

def rising (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a≤b) && rising b bs
theorem ascending (a : Nat) : ∀ xs,rising a xs=true → (a::xs).Pairwise (·≤·)
  | [],_ => by simp
  | b::bs,h => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ascending b bs h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp tail).1 x rest)
def sorted (xs : List Nat) := rising 0 xs
theorem sound {xs : List Nat} (h : sorted xs=true) : xs.Pairwise (·≤·) := (List.pairwise_cons.mp (ascending 0 xs h)).2
end BudgetWalk.Market.LinearBoard

namespace BudgetWalk.Market
open Ambient Mask Lanes Prices Book

structure Board where
  reserves : List ℕ
  low : ℕ
  levels : Levels
  tags : Names
  start : ℕ
  n : ℕ
  top : ℕ
  book : Book.Prefix
  packet : Sweep.Packet
  deriving Lean.ToExpr

def eligible (mask : ℕ) (x : Charge) := decide (2≤x.p) &&
  (x.mask &&& mask == x.mask) && (x.value == token (chargeFee x))

def boardOK (pool : ℕ → RowData) (t : Board) : Bool := (t.start==basis t.n) && (
  t.packet.ok t.n t.book.items && t.levels.sorted && (
  let test := rowOK pool t.book t.low t.levels
  (t.tags.keys == t.reserves) && LinearBoard.sorted t.reserves && t.book.ok t.n 0 t.top &&
    t.book.items.all (eligible t.start) && decide (totalValue t.book.items < base ∧ t.book.items.length < radix) &&
    test 1 t.start 0 && fast (fun q => t.tags.get q) t.levels test t.reserves 1 t.start 0 (t.levels.cap t.start)))

structure BoardSound (t : Board) : Prop where
  packet : t.packet.ok t.n t.book.items=true
  names : t.tags.keys=t.reserves
  ok : t.book.ok t.n 0 t.top=true
  costs : ∀ x ∈ t.book.items,2≤x.p ∧ x.mask &&& basis t.n=x.mask ∧ x.value=token (chargeFee x)
  limits : totalValue t.book.items < base ∧ t.book.items.length < radix
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Subperm t.reserves → (∀q ∈ O,0<q) →
    (w,F) ∈ splits O → 1 ≤ i → p+1=2^i*w → p.Prime → t.low≤p → p<H → p∉fixed →
    H ≤ t.levels.cap (fold (fun q => t.tags.get q) t.start O) →
    (fold (fun q => t.tags.get q) t.start O).testBit (80*b)=true →
    ∃ x ∈ t.book.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit (80*b)=true

theorem audit {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true) (t : Board) (ok : boardOK pool t=true) :
    BoardSound t := by
  simp only [boardOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨initial,ok⟩ := ok
  obtain ⟨⟨packet,hm⟩,⟨⟨⟨⟨⟨⟨names,sorted⟩,book⟩,items⟩,size⟩,first⟩,all⟩⟩ := ok
  have sorted := LinearBoard.sound sorted
  rw [fast_eq _ _ _ hm _ _ _ _ sorted] at all
  refine ⟨packet,beq_iff_eq.mp names,book,?_,size,?_⟩
  · intro x hx
    specialize items x hx
    simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at items
    rw [beq_iff_eq.mp initial] at items
    exact ⟨items.1.1,items.1.2,items.2⟩
  · intro O F w p i b H sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub pos sp ip eq pr lo hi nf lim bit

def lookupPrice (b : Board) (i kind k : Nat) :=
  let id := 3*i+kind
  if Sweep.slot b.packet.cuts id=k then Sweep.slot b.packet.amounts id else digit (b.book.read b.n k) i

theorem lookup_eq {b : Board} (ok : BoardSound b) {i kind k : Nat} (idx : i<b.n) (ty : kind<3) :
    lookupPrice b i kind k=digit (b.book.read b.n k) i := by
  simp only [lookupPrice]
  split
  · rename_i matchCut
    have h := Sweep.Packet.sound (price_order _ ok.ok) ok.packet (i:=3*i+kind) (by omega)
    rw [matchCut,show (3*i+kind)/3=i by omega] at h
    exact h
  · rfl
def rangePrice (b : Board) (i u v l h : Nat) := lookupPrice b i v h-lookupPrice b i u l
theorem range_eq {b : Board} (ok : BoardSound b) {i u v l h : Nat} (idx : i<b.n) (hu : u<3) (hv : v<3) :
    rangePrice b i u v l h=reading b.n i l h b.book := by
  simp only [rangePrice,lookup_eq ok idx hu,lookup_eq ok idx hv,reading]

theorem read_fields {t : Board} (s : BoardSound t) {i l h : ℕ} (idx : i<t.n) (lim : l≤h) :
    reading t.n i l h t.book % radix=(active i l h t.book).length ∧
    reading t.n i l h t.book / radix=((active i l h t.book).map chargeFee).sum :=
  fields s.ok idx (fun _ hx => (s.costs _ hx).2.1) s.limits.1 s.limits.2 (fun _ hx => (s.costs _ hx).2.2) lim

end BudgetWalk.Market



/-! The least prime lies below the certified cutoff and has an explicitly checked successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices Book Loss

structure Claim where
  b : ℕ
  cutoff : ℕ
  exactProduct : Bool
  picks : List ℕ
  deriving Lean.ToExpr

def fails (board : Board) (c : Claim) (A B H n : ℕ) : Bool :=
  let V := c.cutoff
  if c.exactProduct then
    let xs := active c.b V H board.book
    xs.all (fun x => x.j==jump x.p) && decide (((2^256+1)*B*(H+1)^(n+1))*(xs.map (fun x => x.j*(x.p+1))).prod <
      (2^256*A*(H-1)^n*(H-3))*(xs.map (fun x => x.j*x.p-1)).prod)
  else decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee n H+rangePrice board c.b 1 2 V H / radix)<scale*(2^256*A))

theorem fails_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {board : Board} {c : Claim}
    (s : Feasible R O N A B) (ok : BoardSound board) (high : 5≤H) (idx : c.b<board.n)
    (low : c.cutoff≤H) (run : fails board c A B H O.length=true)
    (cover : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → ∃ x ∈ active c.b c.cutoff H board.book,x.p=q ∧ x.j=jump q) : False := by
  let xs := active c.b c.cutoff H board.book
  let qs := xs.map Charge.p
  have lift : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := fun q h hh hr =>
    by
      obtain ⟨x,hx,eq,_⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,hx,eq⟩
  have cost (x : Charge) (hx : x ∈ xs) := ok.costs x ((active_sub _ _ _ _).subset hx)
  have cp : ∀ q ∈ qs,2≤q := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (cost _ hx).1
  simp only [fails,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at run
  split at run
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at run
    have actual : ∀ x∈xs,x.j=jump x.p := run.1
    have reach := reach_numbers s high qs cp lift
    have eq₁ : xs.map (fun x => x.j*x.p-1) = qs.map (fun q => jump q*q-1) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    have eq₂ : xs.map (fun x => x.j*(x.p+1)) = qs.map (fun q => jump q*(q+1)) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    exact (not_lt_of_ge reach) (eq₁ ▸ eq₂ ▸ of_decide_eq_true run.2)
  · let ys := xs.filter (fun x => x.j=jump x.p)
    let ps := ys.map Charge.p
    have reach := additive s high ps (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (cost _ (List.mem_filter.mp hx).1).1) (by
      intro q h hh hr
      obtain ⟨x,hx,ep,ej⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa [ep] using ej⟩,ep⟩)
    have eqs : ys.map chargeFee = ps.map (fun p => fee (jump p) p) := by
      simp only [ps,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by simp only [chargeFee,of_decide_eq_true (List.mem_filter.mp hx).2])
    have sub : (ys.map chargeFee).sum ≤ (xs.map chargeFee).sum :=
      ((List.filter_sublist (l:=xs)).map chargeFee).sum_le_sum (by simp)
    have fees := (read_fields ok idx low).2
    change reading board.n c.b c.cutoff H board.book / radix = (xs.map chargeFee).sum at fees
    rw [eqs,←fees] at sub
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub _)) _))) (of_decide_eq_true run)


def pickedOK (board : Board) (c : Claim) (L t : ℕ) (O : List ℕ)
    (next : ℕ → ℕ → List ℕ → Bool) (p : ℕ) : Bool :=
  match board.book.find p with
  | none => false
  | some x => decide (L≤x.p ∧ x.p<c.cutoff ∧ x.p=p) && x.mask.testBit (80*c.b) &&
      next (p+1) (t+x.i) (p::(remains O x.w).reverse)

end BudgetWalk.Market
namespace BudgetWalk.Market
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  picks : List Nat

def names (a : Array (Nat × Nat)) : Nat → Nat → Nat → Names
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let (q,m) := a[mid]?.getD (0,0)
    .node q m (names a k l mid) (names a k (mid+1) h)

def priceTree (a : Array Charge) : Nat → Nat → Nat → Book.Prefix
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let x := a[mid]?.getD ⟨0,0,0,0,0,0⟩
    let left := priceTree a k l mid
    let right := priceTree a k (mid+1) h
    .node x 0 left right

def packet (states : List Trace) (entries : Array Charge) : Sweep.Packet := Id.run do
  let cuts := (states.flatMap (fun a => [a.low,a.v,a.high])).toArray
  let ids := (Array.range cuts.size).qsort (fun i j => cuts[i]!<cuts[j]!)
  let mut amounts := Array.replicate cuts.size 0
  let mut pos := 0
  let mut acc := 0
  for id in ids do
    while pos < entries.size do
      let a := entries[pos]?.getD ⟨0,0,0,0,0,0⟩
      if cuts[id]!≤a.p then break
      acc := acc+a.mask*a.value
      pos := pos+1
    amounts := amounts.set! id (digit acc (id/3))
  let pack := fun (a : Array Nat) => a.foldr (fun x z => x+(z <<< 96)) 0
  return ⟨pack cuts,pack amounts,ids.toList⟩

def make (pool : ℕ → RowData) (states : List Trace) : Board := Id.run do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut used : Std.HashMap Nat Nat := {}
  let mut mark := 1
  let mut start := 0
  let mut caps : Array (Nat × Nat) := #[(0,0)]
  let mut low := (states.head?.map Trace.low).getD 0
  for a in states do
    for q in a.key.O do tags := tags.insert q (tags.getD q 0 ||| mark)
    caps := caps.push (mark,a.high)
    start := start ||| mark
    mark := mark <<< 80
    low := min low a.low
    if 0<a.high then
      for (w,_) in products a.high a.key.O do used := used.insert w a.high
  let base := tags.toList.mergeSort (fun a b => a.1≤b.1)
  let qs := (base.flatMap (fun x => List.replicate (states.foldl (fun k a => max k (a.key.O.count x.1)) 1) x)).toArray
  let mut atoms : List Charge := []
  for (w,H) in used.toList do
    let m := qs.foldl (fun v qm => if w%qm.1==0 then v &&& qm.2 else v) start
    for z in (pool w).hits do
      let p := hitPrime z
      if low≤p ∧ p<H ∧ (547<p ∨ p∉fixed) then
        let j := hitJump z
        atoms := ⟨p,m,token (fee j p),w,j,((p+1)/w).log2⟩::atoms
  let entries := (atoms.mergeSort (fun a b => a.p≤b.p)).toArray
  return ⟨qs.toList.map Prod.fst,low,highTree caps (caps.size.log2+3) 0 caps.size,
    names qs (qs.size.log2+3) 0 qs.size,start,states.length,entries.foldl (fun v x => max v (x.p+1)) 1,
    priceTree entries (entries.size.log2+3) 0 entries.size,packet states entries⟩

end BudgetWalk.Market

/-! An odd prime of multiplicity at most one in the reserves can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2) (one : O.count r ≤ 1)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  have budget := listBudget s pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  by_cases h : r ∈ R
  · rw [if_pos h, List.count_eq_zero_of_not_mem (fun m => s.free _ m h)] at budget
    omega
  · rw [if_neg h] at budget
    omega
end BudgetWalk


/-! Distinct proposed rebates each certify a different charge which cannot belong to the actual ledger. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss
structure Pair where
  reserve : ℕ
  x : ℕ
  y : ℕ
  saving : ℕ
  deriving Lean.ToExpr
def ends (d : Pair) := [d.x,d.y]
def coins (ds : List Pair) := (ds.map Pair.saving).sum

theorem select (xs : List Charge) : ∀ ds : List Pair,(ds.flatMap ends).Nodup →
    (∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) →
    ∃ taken : List Charge,taken.Nodup ∧ taken⊆xs ∧ (∀ a∈taken,a.p∈ds.flatMap ends) ∧
      coins ds ≤ (taken.map chargeFee).sum
  | [],_,_ => ⟨[],by simp [coins]⟩
  | d::ds,nd,h => by
    simp only [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨a,mem,tag,gain⟩ := h d (by simp)
    obtain ⟨taken,uniq,sub,known,amt⟩ := select xs ds nd.2.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have fresh : a∉taken := fun ha => nd.2.2 _ tag _ (known _ ha) rfl
    refine ⟨a::taken,List.nodup_cons.mpr ⟨fresh,uniq⟩,List.cons_subset.mpr ⟨mem,sub⟩,?_,?_⟩
    · intro b hb
      simp only [List.flatMap_cons,List.mem_append]
      exact (List.mem_cons.mp hb).elim (fun eq => Or.inl (eq ▸ tag)) (fun h => Or.inr (known _ h))
    · exact Nat.add_le_add gain amt

theorem discount (xs : List Charge) (ds : List Pair) (nd : (ds.flatMap ends).Nodup)
    (given : ∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) : coins ds ≤ (xs.map chargeFee).sum := by
  obtain ⟨taken,uniq,sub,_,amt⟩ := select xs ds nd given
  obtain ⟨zs,perm,sublist⟩ := uniq.subperm sub
  have le : (zs.map chargeFee).sum ≤ (xs.map chargeFee).sum := (sublist.map _).sum_le_sum (by simp)
  rw [(perm.map chargeFee).sum_eq] at le
  exact amt.trans le

def entry (b : Board) (c : Claim) (H p n : ℕ) :=
  match b.book.find p with
  | none => false
  | some x => decide (x.p=p ∧ c.cutoff≤p ∧ p<H ∧ n≤chargeFee x) && x.mask.testBit (80*c.b)

theorem member {b : Board} {c : Claim} {H p n : ℕ} (yes : entry b c H p n=true) :
    ∃ x∈active c.b c.cutoff H b.book,x.p=p ∧ n≤chargeFee x := by
  unfold entry at yes
  split at yes
  · contradiction
  · rename_i x e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨eq,lo,hi,amt⟩,bit⟩ := yes
    exact ⟨x,membership.mpr ⟨find_mem _ e,eq ▸ lo,eq ▸ hi,bit⟩,eq,amt⟩

def good (b : Board) (c : Claim) (H : ℕ) (O : List ℕ) (d : Pair) :=
  decide (d.x≠d.y ∧ d.reserve∈O ∧ O.count d.reserve ≤ 1 ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,one,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd one rx ry)),by simp [ends,ea],amt⟩
  · obtain ⟨a,mem,ea,amt⟩ := member ex
    exact ⟨a,mem,ea ▸ x,by simp [ends,ea],amt⟩
end BudgetWalk.Market.Rebate


/-! A packed window includes every small actual root. Incompatible pairs lower its available total. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss

theorem splitCost (f : Charge → Bool) : ∀ xs : List Charge,
    ((xs.filter f).map chargeFee).sum + ((xs.filter (fun a => !(f a))).map chargeFee).sum =
      (xs.map chargeFee).sum
  | [] => by simp
  | a::xs => by
    cases h : f a <;> simp [List.filter_cons,h,←splitCost f xs,Nat.add_left_comm,Nat.add_assoc]

def discounted (b : Board) (c : Claim) (ds : List Pair) (A B H : ℕ) (O : List ℕ) :=
  if ds.isEmpty then fails b c A B H O.length else
    decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee O.length H+(rangePrice b c.b 1 2 c.cutoff H/radix-coins ds))
      < scale*(2^256*A)) &&
    decide ((ds.flatMap ends).Nodup) && ds.all (good b c H O)

theorem discounted_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {ds : List Pair}
    (s : Feasible R O N A B) (ok : BoardSound b) (hi : 5≤H) (idx : c.b<b.n) (lo : c.cutoff≤H)
    (yes : discounted b c ds A B H O=true)
    (cover : ∀ q∈R,q<H → (∀ r∈R,¬r∣q+1) → ∃ x∈active c.b c.cutoff H b.book,x.p=q ∧ x.j=jump q) : False := by
  classical
  simp only [discounted,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at yes
  split at yes
  · exact fails_sound s ok hi idx lo yes cover
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    obtain ⟨⟨fail,nd⟩,pairs⟩ := yes
    let xs := active c.b c.cutoff H b.book
    let f : Charge → Bool := fun x => decide (x.p∈R ∧ x.j=jump x.p)
    let ys := xs.filter f
    let ps := ys.map Charge.p
    have reach := additive s hi ps (by
      intro q h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok.costs _ ((active_sub _ _ _ _).subset (List.mem_filter.mp hx).1)).1) (by
      intro q h hh root
      obtain ⟨x,hx,eq,ej⟩ := cover q h hh root
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [f,eq,h,ej]⟩,eq⟩)
    have amounts : (ys.map chargeFee) = ps.map (fun q => fee (jump q) q) := by
      simp only [ps,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro x hx
      exact congrArg (fun j => fee j x.p) (of_decide_eq_true (List.mem_filter.mp hx).2 : x.p∈R ∧ x.j=jump x.p).2
    have back := discount (xs.filter (fun x => !(f x))) ds nd (by
      intro d hd
      obtain ⟨a,mem,absent,ends,gain⟩ := missing s (pairs _ hd)
      exact ⟨a,List.mem_filter.mpr ⟨mem,by simp [f,absent]⟩,ends,gain⟩)
    have split := splitCost f xs
    have total := (read_fields ok idx lo).2
    change reading b.n c.b c.cutoff H b.book/radix=(xs.map chargeFee).sum at total
    have budget : (ys.map chargeFee).sum ≤ reading b.n c.b c.cutoff H b.book/radix-coins ds := by
      dsimp only [ys]
      omega
    rw [←amounts] at reach
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) _))) fail
end BudgetWalk.Market.Rebate

/-! Least-prime closure using either ordinary range prices or exclusive bills. -/
namespace BudgetWalk.Market.Rebate
open Mask Ambient Lanes Prices Book Loss
def accepts (board : Board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) : Bool :=
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let m := fold (fun q => board.tags.get q) board.start O
  decide (B*(2^256+1)<A*2^256) && (decide (U≤L) ||
    (decide (c.b<board.n ∧ board.low≤L ∧ H≤board.levels.cap m ∧ L≤c.cutoff ∧ c.cutoff≤U) &&
    m.testBit (80*c.b) && (decide (U≤c.cutoff) || discounted board c bs A B H O) &&
    decide (c.picks.Nodup ∧ rangePrice board c.b 0 1 L c.cutoff % radix ≤ c.picks.length) &&
    c.picks.all (pickedOK board c L t O next) && O.all (fun q => decide (O.count q ≤ board.reserves.count q))))

theorem accepts_sound {board : Board} (ok : BoardSound board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool)
    (children : ∀ N t O,next N t O=true → Dead N t O) {N t : ℕ} {O : List ℕ}
    (res : accepts board c bs next N t O=true) : Dead N t O := by
  intro R s
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let V := c.cutoff
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  obtain ⟨margin,run⟩ := res
  obtain ⟨z,hz,zU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
  let p := R.min' ⟨z,hz⟩
  have hp : p ∈ R := R.min'_mem _
  have least : ∀ q ∈ R,p ≤ q := fun q hq => R.min'_le q hq
  have hi : p<U := (least z hz).trans_lt zU
  have lb : ∀ q ∈ R,L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
  obtain ⟨⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩,mult⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O.Subperm board.reserves := List.subperm_ext_iff.mpr mult
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
      (lo.trans (lb q hq)) hh (fun h => s.absent q h hq) limit bit
  have pv : p<V := by
    rcases short with done | fail
    · exact hi.trans_le done
    · by_contra! beyond
      apply discounted_sound s ok high idx (vu.trans uH) fail
      intro q hq hh root
      obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq root
      obtain ⟨x,hx,e,_,_,ej,on⟩ := lookup hq hh sp ip eq
      exact ⟨x,membership.mpr ⟨hx,e ▸ beyond.trans (least q hq),e ▸ hh,on⟩,e,ej⟩
  obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
  obtain ⟨x,hx,ep,ew,ei,_,on⟩ := lookup hp (hi.trans_le uH) sp ip eq
  have hx' : x ∈ active c.b L V board.book := membership.mpr ⟨hx,ep ▸ lb p hp,ep ▸ pv,on⟩
  have inWindow {q : ℕ} (hq : q ∈ c.picks) : ∃ a ∈ active c.b L V board.book,a.p=q := by
    have valid := tested q hq
    simp only [pickedOK] at valid
    split at valid
    · contradiction
    · rename_i a found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨a,membership.mpr ⟨find_mem _ found,valid.1.1.1,valid.1.1.2.1,valid.1.2⟩,valid.1.1.2.2⟩
  have size := (read_fields ok idx lv).1
  have mem := covers_by_count nums.1 (fun q hq => inWindow hq) (size ▸ nums.2) x hx'
  have yes := tested p (ep ▸ mem)
  have found := Book.found _ ok.ok x hx
  rw [ep] at found
  simp only [pickedOK,found,Bool.and_eq_true,ew,ei] at yes
  have wp : 0<w := by
    by_contra! fail
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have log : ((p+1)/w).log2=i := by rw [eq,Nat.mul_div_cancel _ wp,Nat.log2_two_pow]
  have after := next_dyadic s hp least sp eq
  rw [log] at after
  have perm : (p::(remains O w).reverse).Perm (p::F.reverse) :=
    List.Perm.cons p ((List.reverse_perm _).trans ((rest s.reserves sp).trans (List.reverse_perm F).symm))
  exact (children _ _ _ yes.2).perm perm _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual closures. -/
namespace BudgetWalk.Market.Rebate
open Ambient

inductive Routes where
  | nil
  | node (floor : ℕ) (c : Claim) (bs : List Pair) (kids siblings : Routes)
  deriving Lean.ToExpr

def follow (b : Board) (out : ℕ → ℕ → List ℕ → Bool) : Routes → ℕ → ℕ → List ℕ → Bool
  | .nil,_,_,_ => false
  | .node f c bs kids rest,N,t,O =>
    if f=N then accepts b c bs (fun n u os => follow b out kids n u os || out n u os) N t O
    else follow b out rest N t O

theorem follow_sound (b : Board) (ok : BoardSound b) (out : ℕ → ℕ → List ℕ → Bool)
    (closed : ∀ N t O,out N t O=true → Dead N t O) :
    ∀ ns N t O,follow b out ns N t O=true → Dead N t O
  | .nil,_,_,_,h => by simp [follow] at h
  | .node f c bs kids rest,N,t,O,h => by
    simp only [follow] at h
    split at h
    · apply accepts_sound ok c bs _ _ h
      intro n u os next
      simp only [Bool.or_eq_true] at next
      rcases next with inner | outer
      · exact follow_sound b ok out closed kids n u os inner
      · exact closed n u os outer
    · exact follow_sound b ok out closed rest N t O h

inductive Parts where
  | nil
  | group (k : Key) (b : Board) (nodes : Routes) (children siblings : Parts)
  deriving Lean.ToExpr

def hasRoot (N t : ℕ) (O : List ℕ) : Parts → Bool
  | .nil => false
  | .group k _ _ _ rest => (k.N==N && k.t==t && k.O==O) || hasRoot N t O rest

def checkPart (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : Key) (b : Board) (ns : Routes) (kids : Parts) :=
  boardOK pool b && follow b (fun N t O => hasRoot N t O kids || cut N t O) ns k.N k.t k.O

inductive Checked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Parts → Prop where
  | nil : Checked pool cut .nil
  | group {k b ns kids siblings} : checkPart pool cut k b ns kids = true →
    Checked pool cut kids → Checked pool cut siblings → Checked pool cut (.group k b ns kids siblings)

theorem close (pool : ℕ → RowData) (valid : ∀ w,(pool w).valid=true)
    (cut : ℕ → ℕ → List ℕ → Bool) (ext : ∀ N t O,cut N t O=true → Dead N t O)
    {parts : Parts} (ok : Checked pool cut parts) : ∀ N t O,hasRoot N t O parts=true → Dead N t O := by
  induction ok with
  | nil => intro N t O h; simp [hasRoot] at h
  | @group k b ns kids siblings run _ _ ihc ihs =>
    intro N t O h
    simp only [hasRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [checkPart,Bool.and_eq_true] at run
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | tail
    · apply follow_sound b (audit valid b run.1) _ _ ns _ _ _ run.2
      intro N t O yes
      rw [Bool.or_eq_true] at yes
      exact yes.elim (ihc N t O) (ext N t O)
    · exact ihs _ _ _ tail

end BudgetWalk.Market.Rebate


/-! Generate numerical price and adjacency data. The subsequent kernel check verifies both independently. -/
namespace BudgetWalk.Market.Rebate
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  bills : List Pair
  picks : List Nat

inductive TreeTrace where
  | node (row : Trace) (kids : List TreeTrace)

def options (O : List Nat) (ps : List Entry) : List Pair := Id.run do
  let mut out := []
  for x in ps do
    for y in ps do
      if x.p < y.p then
        let g := Nat.gcd x.w y.w
        if g>1 then
          if let some r := O.find? (fun q => g%q==0 && decide (O.count q ≤ 1)) then
            out := ⟨r,x.p,y.p,min (fee x.j x.p) (fee y.j y.p)⟩::out
  return out.mergeSort (fun a b => decide (b.saving<a.saving ∨ (a.saving=b.saving ∧
    (a.x<b.x ∨ (a.x=b.x ∧ a.y≤b.y)))))

def choose (need : Nat) (ds : List Pair) : Option (List Pair) := Id.run do
  let mut used : List Nat := []
  let mut picked := []
  let mut total := 0
  for d in ds do
    if d.x∉used ∧ d.y∉used then
      picked := d::picked
      used := d.x::d.y::used
      total := total+d.saving
      if total≥need then return some picked
      if picked.length≥3 then return none
  return none

def stronger (O : List Nat) (A B H : Nat) (all good : List Entry) : Option (Nat × List Pair) :=
  good.reverse.findSome? fun x =>
    let ps := all.filter (fun y => x.p≤y.p)
    let used := ps.foldl (fun f y => f+fee y.j y.p) (bigFee O.length H)
    let delta := (2^256*A)-(2^256+1)*B
    if 2^256*A*used < Loss.scale*delta then some (x.p,[]) else
      let needed := (2^256*A*used-Loss.scale*delta)/(2^256*A)+1
      (choose needed (options O ps)).map (fun ds => (x.p,ds))

def explore (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Nat → Nat → Nat → List Nat → TreeTrace
  | 0,N,t,O => .node ⟨⟨N,t,O⟩,N,0,N,false,[],[]⟩ []
  | k+1,N,t,O =>
    let A : Nat := 3*O.prod
    let B : Nat := 2^t
    let U : Nat := BudgetWalk.cutoff A B O.length
    let L : Nat := max N (B/(A-B)+1)
    let H : Nat := 8*U
    if U≤L then .node ⟨⟨N,t,O⟩,L,0,L,false,[],[]⟩ [] else
      let xs := (collect pool L H O).getD []
      let good := children U (xs.insertionSort BudgetWalk.descending)
        (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))
      let picks := good.map Entry.p
      let V : Nat := xs.foldl (fun v x => if x.p<U ∧ x.p∉picks then min v x.p else v) U
      let cost : Nat := xs.foldl (fun f x => if V≤x.p then f+fee x.j x.p else f) (bigFee O.length H)
      let exactFlag : Bool := (V < U) && Nat.ble (Loss.scale*(2^256*A)) (Loss.scale*((2^256+1)*B)+(2^256*A)*cost)
      let selected := stronger O A B H xs good
      let (v,bs) := selected.getD (V,[])
      let children := good.filter (fun y => y.p<v)
      TreeTrace.node ⟨⟨N,t,O⟩,L,H,v,exactFlag,bs,children.map Entry.p⟩ (children.filterMap (fun x =>
        let T := t+((x.p+1)/x.w).log2
        let os := x.p::x.kept
        if cut (x.p+1) T os then none else some (explore pool cut k (x.p+1) T os)))

inductive Draft where
  | nil
  | node (row : Trace) (kids siblings : Draft)

def fill (states : List Trace) : Draft → Routes
  | .nil => .nil
  | .node r kids siblings =>
    let b := states.findIdx (fun t => t.key.N == r.key.N && t.key.t == r.key.t && t.key.O == r.key.O)
    .node r.key.N ⟨b,r.v,r.exactFlag,r.picks⟩ r.bills (fill states kids) (fill states siblings)

structure Bundle where
  row : Trace
  all : List Trace
  count : Nat
  nodes : Draft
  below : Parts

def appendParts : Parts → Parts → Parts
  | .nil,t => t
  | .group k b n c s,t => .group k b n c (appendParts s t)

def emit (pool : ℕ → RowData) (b : Bundle) (rest : Parts) : Parts :=
  let states := b.all.mergeSort (fun a b => a.high ≤ b.high)
  .group b.row.key (Market.make pool (states.map (fun a => ⟨a.key,a.low,a.high,a.v,a.exactFlag,a.picks⟩))) (fill states (.node b.row b.nodes .nil)) b.below rest

def arrange (pool : ℕ → RowData) (cap : Nat) : Nat → TreeTrace → Bundle
  | 0,.node row _ => ⟨row,[row],1,.nil,.nil⟩
  | k+1,.node row kids =>
    kids.foldl (fun acc c =>
      let child := arrange pool cap k c
      if acc.count+child.count ≤ cap && (decide child.row.key.O.Nodup == decide row.key.O.Nodup) then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)
def Closed (cs : List Key) := ∀ k ∈ cs, Dead k.N k.t k.O
theorem nilClosed : Closed [] := by simp [Closed]
theorem pushClosed {k : Key} {ks : List Key} (hk : Dead k.N k.t k.O) (hs : Closed ks) : Closed (k::ks) := by
  intro a h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hk
  · exact hs _ tail
theorem cacheClosed (cs : List Key) (c : Closed cs) (N t : ℕ) (O : List ℕ) :
    cache cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact c _ mem
def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O
theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Parts) (c : Closed cs)
    (h : Market.Rebate.Checked pool (cache cs) p := by
      repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
      all_goals decide +kernel)
    (ok : Market.Rebate.hasRoot k.N k.t k.O p = true := by decide +kernel) : Dead k.N k.t k.O :=
  Market.Rebate.close pool valid (cache cs) (cacheClosed cs c) h _ _ _ ok

theorem verifyParts (cs : List Key) (p : Market.Rebate.Parts) (h : Market.Rebate.Checked pool (cache cs) p := by
  repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
  all_goals decide +kernel) : Market.Rebate.Checked pool (cache cs) p := h


def ck0 : Key := ⟨8192,57,[8191, 4111, 31, 103, 73, 6121]⟩
def cl0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part0 : Market.Rebate.Parts := eval% proposeParts ck0 cl0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed0 : Market.Rebate.Checked pool (cache cl0) part0 := verifyParts _ _
theorem done0 : Dead ck0.N ck0.t ck0.O := stitch ck0 cl0 part0 nilClosed passed0
def ck1 : Key := ⟨6122,44,[6121, 73, 103, 31, 4111]⟩
def cl1 : List Key := [ck0]
set_option maxRecDepth 131072 in
noncomputable def part1 : Market.Rebate.Parts := eval% proposeParts ck1 cl1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed1 : Market.Rebate.Checked pool (cache cl1) part1 := verifyParts _ _
theorem done1 : Dead ck1.N ck1.t ck1.O := stitch ck1 cl1 part1 (pushClosed done0 nilClosed) passed1
def ck2 : Key := ⟨8192,60,[8191, 3967, 257, 103, 73, 6121]⟩
def cl2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part2 : Market.Rebate.Parts := eval% proposeParts ck2 cl2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed2 : Market.Rebate.Checked pool (cache cl2) part2 := verifyParts _ _
theorem done2 : Dead ck2.N ck2.t ck2.O := stitch ck2 cl2 part2 nilClosed passed2
def ck3 : Key := ⟨3968,46,[3967, 257, 103, 73, 3061]⟩
def cl3 : List Key := [ck2]
set_option maxRecDepth 131072 in
noncomputable def part3 : Market.Rebate.Parts := eval% proposeParts ck3 cl3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed3 : Market.Rebate.Checked pool (cache cl3) part3 := verifyParts _ _
theorem done3 : Dead ck3.N ck3.t ck3.O := stitch ck3 cl3 part3 (pushClosed done2 nilClosed) passed3
def ck4 : Key := ⟨3062,39,[3061, 73, 103, 31, 257]⟩
def cl4 : List Key := [ck1,ck3]
set_option maxRecDepth 131072 in
noncomputable def part4 : Market.Rebate.Parts := eval% proposeParts ck4 cl4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed4 : Market.Rebate.Checked pool (cache cl4) part4 := verifyParts _ _
theorem done4 : Dead ck4.N ck4.t ck4.O := stitch ck4 cl4 part4 (pushClosed done1 (pushClosed done3 nilClosed)) passed4
def ck5 : Key := ⟨992,41,[991, 257, 103, 73, 383]⟩
def cl5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part5 : Market.Rebate.Parts := eval% proposeParts ck5 cl5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed5 : Market.Rebate.Checked pool (cache cl5) part5 := verifyParts _ _
theorem done5 : Dead ck5.N ck5.t ck5.O := stitch ck5 cl5 part5 nilClosed passed5
def ck6 : Key := ⟨7934,47,[7933, 823, 257, 73, 383]⟩
def cl6 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part6 : Market.Rebate.Parts := eval% proposeParts ck6 cl6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed6 : Market.Rebate.Checked pool (cache cl6) part6 := verifyParts _ _
theorem done6 : Dead ck6.N ck6.t ck6.O := stitch ck6 cl6 part6 nilClosed passed6
def ck7 : Key := ⟨3968,46,[3967, 383, 73, 257, 823]⟩
def cl7 : List Key := [ck6]
set_option maxRecDepth 131072 in
noncomputable def part7 : Market.Rebate.Parts := eval% proposeParts ck7 cl7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed7 : Market.Rebate.Checked pool (cache cl7) part7 := verifyParts _ _
theorem done7 : Dead ck7.N ck7.t ck7.O := stitch ck7 cl7 part7 (pushClosed done6 nilClosed) passed7
def ck8 : Key := ⟨824,39,[823, 257, 31, 73, 383]⟩
def cl8 : List Key := [ck7]
set_option maxRecDepth 131072 in
noncomputable def part8 : Market.Rebate.Parts := eval% proposeParts ck8 cl8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed8 : Market.Rebate.Checked pool (cache cl8) part8 := verifyParts _ _
theorem done8 : Dead ck8.N ck8.t ck8.O := stitch ck8 cl8 part8 (pushClosed done7 nilClosed) passed8
def ck9 : Key := ⟨618,35,[617, 73, 43, 31, 191]⟩
def cl9 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part9 : Market.Rebate.Parts := eval% proposeParts ck9 cl9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed9 : Market.Rebate.Checked pool (cache cl9) part9 := verifyParts _ _
theorem done9 : Dead ck9.N ck9.t ck9.O := stitch ck9 cl9 part9 nilClosed passed9
def ck10 : Key := ⟨9344,61,[9343, 383, 103, 43, 31, 191, 8191]⟩
def cl10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part10 : Market.Rebate.Parts := eval% proposeParts ck10 cl10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed10 : Market.Rebate.Checked pool (cache cl10) part10 := verifyParts _ _
theorem done10 : Dead ck10.N ck10.t ck10.O := stitch ck10 cl10 part10 nilClosed passed10
def ck11 : Key := ⟨3968,48,[3967, 191, 43, 103, 73, 383]⟩
def cl11 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part11 : Market.Rebate.Parts := eval% proposeParts ck11 cl11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed11 : Market.Rebate.Checked pool (cache cl11) part11 := verifyParts _ _
theorem done11 : Dead ck11.N ck11.t ck11.O := stitch ck11 cl11 part11 nilClosed passed11
def ck12 : Key := ⟨384,41,[383, 73, 103, 43, 31, 191]⟩
def cl12 : List Key := [ck10,ck11]
set_option maxRecDepth 131072 in
noncomputable def part12 : Market.Rebate.Parts := eval% proposeParts ck12 cl12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed12 : Market.Rebate.Checked pool (cache cl12) part12 := verifyParts _ _
theorem done12 : Dead ck12.N ck12.t ck12.O := stitch ck12 cl12 part12 (pushClosed done10 (pushClosed done11 nilClosed)) passed12
def ck13 : Key := ⟨192,34,[191, 3, 31, 43, 103, 73]⟩
def cl13 : List Key := [ck9,ck12]
set_option maxRecDepth 131072 in
noncomputable def part13 : Market.Rebate.Parts := eval% proposeParts ck13 cl13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed13 : Market.Rebate.Checked pool (cache cl13) part13 := verifyParts _ _
theorem done13 : Dead ck13.N ck13.t ck13.O := stitch ck13 cl13 part13 (pushClosed done9 (pushClosed done12 nilClosed)) passed13
def ck14 : Key := ⟨50222,53,[50221, 3, 3, 31, 8191, 26161]⟩
def cl14 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part14 : Market.Rebate.Parts := eval% proposeParts ck14 cl14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed14 : Market.Rebate.Checked pool (cache cl14) part14 := verifyParts _ _
theorem done14 : Dead ck14.N ck14.t ck14.O := stitch ck14 cl14 part14 nilClosed passed14
def ck15 : Key := ⟨25112,51,[25111, 127, 3, 3, 31, 103, 8191]⟩
def cl15 : List Key := [ck14]
set_option maxRecDepth 131072 in
noncomputable def part15 : Market.Rebate.Parts := eval% proposeParts ck15 cl15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed15 : Market.Rebate.Checked pool (cache cl15) part15 := verifyParts _ _
theorem done15 : Dead ck15.N ck15.t ck15.O := stitch ck15 cl15 part15 (pushClosed done14 nilClosed) passed15
def ck16 : Key := ⟨18542,49,[18541, 3, 3, 31, 43, 103, 8191]⟩
def cl16 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part16 : Market.Rebate.Parts := eval% proposeParts ck16 cl16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed16 : Market.Rebate.Checked pool (cache cl16) part16 := verifyParts _ _
theorem done16 : Dead ck16.N ck16.t ck16.O := stitch ck16 cl16 part16 nilClosed passed16
def ck17 : Key := ⟨18288,52,[18287, 31, 43, 103, 73, 8191]⟩
def cl17 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part17 : Market.Rebate.Parts := eval% proposeParts ck17 cl17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed17 : Market.Rebate.Checked pool (cache cl17) part17 := verifyParts _ _
theorem done17 : Dead ck17.N ck17.t ck17.O := stitch ck17 cl17 part17 nilClosed passed17
def ck18 : Key := ⟨48768,64,[48767, 16381, 31, 103, 73, 33023]⟩
def cl18 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part18 : Market.Rebate.Parts := eval% proposeParts ck18 cl18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed18 : Market.Rebate.Checked pool (cache cl18) part18 := verifyParts _ _
theorem done18 : Dead ck18.N ck18.t ck18.O := stitch ck18 cl18 part18 nilClosed passed18
def ck19 : Key := ⟨33024,57,[33023, 73, 103, 31, 3, 127, 16381]⟩
def cl19 : List Key := [ck18]
set_option maxRecDepth 131072 in
noncomputable def part19 : Market.Rebate.Parts := eval% proposeParts ck19 cl19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed19 : Market.Rebate.Checked pool (cache cl19) part19 := verifyParts _ _
theorem done19 : Dead ck19.N ck19.t ck19.O := stitch ck19 cl19 part19 (pushClosed done18 nilClosed) passed19
def ck20 : Key := ⟨28032,56,[28031, 103, 43, 31, 3, 127, 16381]⟩
def cl20 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part20 : Market.Rebate.Parts := eval% proposeParts ck20 cl20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed20 : Market.Rebate.Checked pool (cache cl20) part20 := verifyParts _ _
theorem done20 : Dead ck20.N ck20.t ck20.O := stitch ck20 cl20 part20 nilClosed passed20
def ck21 : Key := ⟨253952,64,[253951, 73, 43, 3, 3, 16381, 52321]⟩
def cl21 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part21 : Market.Rebate.Parts := eval% proposeParts ck21 cl21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed21 : Market.Rebate.Checked pool (cache cl21) part21 := verifyParts _ _
theorem done21 : Dead ck21.N ck21.t ck21.O := stitch ck21 cl21 part21 nilClosed passed21
def ck22 : Key := ⟨52322,51,[52321, 16381, 3, 3, 31, 43, 73]⟩
def cl22 : List Key := [ck21]
set_option maxRecDepth 131072 in
noncomputable def part22 : Market.Rebate.Parts := eval% proposeParts ck22 cl22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed22 : Market.Rebate.Checked pool (cache cl22) part22 := verifyParts _ _
theorem done22 : Dead ck22.N ck22.t ck22.O := stitch ck22 cl22 part22 (pushClosed done21 nilClosed) passed22
def ck23 : Key := ⟨26162,50,[26161, 73, 43, 31, 3, 3, 16381]⟩
def cl23 : List Key := [ck22]
set_option maxRecDepth 131072 in
noncomputable def part23 : Market.Rebate.Parts := eval% proposeParts ck23 cl23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed23 : Market.Rebate.Checked pool (cache cl23) part23 := verifyParts _ _
theorem done23 : Dead ck23.N ck23.t ck23.O := stitch ck23 cl23 part23 (pushClosed done22 nilClosed) passed23
def ck24 : Key := ⟨63488,63,[63487, 16381, 127, 3, 3, 103, 25111]⟩
def cl24 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part24 : Market.Rebate.Parts := eval% proposeParts ck24 cl24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed24 : Market.Rebate.Checked pool (cache cl24) part24 := verifyParts _ _
theorem done24 : Dead ck24.N ck24.t ck24.O := stitch ck24 cl24 part24 nilClosed passed24
def ck25 : Key := ⟨25112,52,[25111, 103, 31, 3, 3, 127, 16381]⟩
def cl25 : List Key := [ck24]
set_option maxRecDepth 131072 in
noncomputable def part25 : Market.Rebate.Parts := eval% proposeParts ck25 cl25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed25 : Market.Rebate.Checked pool (cache cl25) part25 := verifyParts _ _
theorem done25 : Dead ck25.N ck25.t ck25.O := stitch ck25 cl25 part25 (pushClosed done24 nilClosed) passed25
def ck26 : Key := ⟨23994,50,[23993, 73, 103, 127, 16381]⟩
def cl26 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part26 : Market.Rebate.Parts := eval% proposeParts ck26 cl26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed26 : Market.Rebate.Checked pool (cache cl26) part26 := verifyParts _ _
theorem done26 : Dead ck26.N ck26.t ck26.O := stitch ck26 cl26 part26 nilClosed passed26
def ck27 : Key := ⟨21024,54,[21023, 103, 43, 31, 127, 16381]⟩
def cl27 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part27 : Market.Rebate.Parts := eval% proposeParts ck27 cl27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed27 : Market.Rebate.Checked pool (cache cl27) part27 := verifyParts _ _
theorem done27 : Dead ck27.N ck27.t ck27.O := stitch ck27 cl27 part27 nilClosed passed27
def ck28 : Key := ⟨19158,50,[19157, 73, 43, 3, 127, 16381]⟩
def cl28 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part28 : Market.Rebate.Parts := eval% proposeParts ck28 cl28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed28 : Market.Rebate.Checked pool (cache cl28) part28 := verifyParts _ _
theorem done28 : Dead ck28.N ck28.t ck28.O := stitch ck28 cl28 part28 nilClosed passed28
def ck29 : Key := ⟨2373248,94,[2373247, 103, 43, 31, 3, 3, 16381, 131071, 1048573]⟩
def cl29 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part29 : Market.Rebate.Parts := eval% proposeParts ck29 cl29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed29 : Market.Rebate.Checked pool (cache cl29) part29 := verifyParts _ _
theorem done29 : Dead ck29.N ck29.t ck29.O := stitch ck29 cl29 part29 nilClosed passed29
def ck30 : Key := ⟨1048574,87,[1048573, 131071, 16381, 3, 3, 31, 43, 103, 18541]⟩
def cl30 : List Key := [ck29]
set_option maxRecDepth 131072 in
noncomputable def part30 : Market.Rebate.Parts := eval% proposeParts ck30 cl30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed30 : Market.Rebate.Checked pool (cache cl30) part30 := verifyParts _ _
theorem done30 : Dead ck30.N ck30.t ck30.O := stitch ck30 cl30 part30 (pushClosed done29 nilClosed) passed30
def ck31 : Key := ⟨2729984,115,[2729983, 524287, 18541, 103, 3, 16381, 131071, 786431]⟩
def cl31 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part31 : Market.Rebate.Parts := eval% proposeParts ck31 cl31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed31 : Market.Rebate.Checked pool (cache cl31) part31 := verifyParts _ _
theorem done31 : Dead ck31.N ck31.t ck31.O := stitch ck31 cl31 part31 nilClosed passed31
def ck32 : Key := ⟨2373248,111,[2373247, 524287, 103, 43, 31, 3, 16381, 131071, 786431]⟩
def cl32 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part32 : Market.Rebate.Parts := eval% proposeParts ck32 cl32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed32 : Market.Rebate.Checked pool (cache cl32) part32 := verifyParts _ _
theorem done32 : Dead ck32.N ck32.t ck32.O := stitch ck32 cl32 part32 nilClosed passed32
def ck33 : Key := ⟨786432,104,[786431, 131071, 16381, 3, 31, 43, 103, 18541, 524287]⟩
def cl33 : List Key := [ck31,ck32]
set_option maxRecDepth 131072 in
noncomputable def part33 : Market.Rebate.Parts := eval% proposeParts ck33 cl33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed33 : Market.Rebate.Checked pool (cache cl33) part33 := verifyParts _ _
theorem done33 : Dead ck33.N ck33.t ck33.O := stitch ck33 cl33 part33 (pushClosed done31 (pushClosed done32 nilClosed)) passed33
def ck34 : Key := ⟨131072,67,[131071, 16381, 3, 3, 31, 43, 103, 18541]⟩
def cl34 : List Key := [ck30,ck33]
set_option maxRecDepth 131072 in
noncomputable def part34 : Market.Rebate.Parts := eval% proposeParts ck34 cl34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed34 : Market.Rebate.Checked pool (cache cl34) part34 := verifyParts _ _
theorem done34 : Dead ck34.N ck34.t ck34.O := stitch ck34 cl34 part34 (pushClosed done30 (pushClosed done33 nilClosed)) passed34
def ck35 : Key := ⟨18542,50,[18541, 103, 43, 31, 3, 3, 16381]⟩
def cl35 : List Key := [ck34]
set_option maxRecDepth 131072 in
noncomputable def part35 : Market.Rebate.Parts := eval% proposeParts ck35 cl35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed35 : Market.Rebate.Checked pool (cache cl35) part35 := verifyParts _ _
theorem done35 : Dead ck35.N ck35.t ck35.O := stitch ck35 cl35 part35 (pushClosed done34 nilClosed) passed35
def ck36 : Key := ⟨18288,53,[18287, 73, 103, 43, 31, 16381]⟩
def cl36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part36 : Market.Rebate.Parts := eval% proposeParts ck36 cl36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed36 : Market.Rebate.Checked pool (cache cl36) part36 := verifyParts _ _
theorem done36 : Dead ck36.N ck36.t ck36.O := stitch ck36 cl36 part36 nilClosed passed36
def ck37 : Key := ⟨16382,49,[16381, 127, 3, 3, 31, 43, 103, 73]⟩
def cl37 : List Key := [ck19,ck20,ck23,ck25,ck26,ck27,ck28,ck35,ck36]
set_option maxRecDepth 131072 in
noncomputable def part37 : Market.Rebate.Parts := eval% proposeParts ck37 cl37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed37 : Market.Rebate.Checked pool (cache cl37) part37 := verifyParts _ _
theorem done37 : Dead ck37.N ck37.t ck37.O := stitch ck37 cl37 part37 (pushClosed done19 (pushClosed done20 (pushClosed done23 (pushClosed done25 (pushClosed done26 (pushClosed done27 (pushClosed done28 (pushClosed done35 (pushClosed done36 nilClosed))))))))) passed37
def ck38 : Key := ⟨13578,49,[13577, 127, 3, 43, 103, 8191]⟩
def cl38 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part38 : Market.Rebate.Parts := eval% proposeParts ck38 cl38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed38 : Market.Rebate.Checked pool (cache cl38) part38 := verifyParts _ _
theorem done38 : Dead ck38.N ck38.t ck38.O := stitch ck38 cl38 part38 nilClosed passed38
def ck39 : Key := ⟨48768,62,[48767, 8191, 73, 43, 31, 3, 13183]⟩
def cl39 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part39 : Market.Rebate.Parts := eval% proposeParts ck39 cl39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed39 : Market.Rebate.Checked pool (cache cl39) part39 := verifyParts _ _
theorem done39 : Dead ck39.N ck39.t ck39.O := stitch ck39 cl39 part39 nilClosed passed39
def ck40 : Key := ⟨3145722,125,[3145721, 131071, 13183, 127, 73, 253951, 524221, 2113471]⟩
def cl40 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part40 : Market.Rebate.Parts := eval% proposeParts ck40 cl40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed40 : Market.Rebate.Checked pool (cache cl40) part40 := verifyParts _ _
theorem done40 : Dead ck40.N ck40.t ck40.O := stitch ck40 cl40 part40 nilClosed passed40
def ck41 : Key := ⟨2113472,124,[2113471, 524221, 253951, 73, 3, 127, 13183, 131071, 524287]⟩
def cl41 : List Key := [ck40]
set_option maxRecDepth 131072 in
noncomputable def part41 : Market.Rebate.Parts := eval% proposeParts ck41 cl41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed41 : Market.Rebate.Checked pool (cache cl41) part41 := verifyParts _ _
theorem done41 : Dead ck41.N ck41.t ck41.O := stitch ck41 cl41 part41 (pushClosed done40 nilClosed) passed41
def ck42 : Key := ⟨196584,83,[196583, 33023, 73, 31, 127, 13183, 131071]⟩
def cl42 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part42 : Market.Rebate.Parts := eval% proposeParts ck42 cl42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed42 : Market.Rebate.Checked pool (cache cl42) part42 := verifyParts _ _
theorem done42 : Dead ck42.N ck42.t ck42.O := stitch ck42 cl42 part42 nilClosed passed42
def ck43 : Key := ⟨195072,89,[195071, 33023, 8191, 73, 31, 13183, 131071]⟩
def cl43 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part43 : Market.Rebate.Parts := eval% proposeParts ck43 cl43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed43 : Market.Rebate.Checked pool (cache cl43) part43 := verifyParts _ _
theorem done43 : Dead ck43.N ck43.t ck43.O := stitch ck43 cl43 part43 nilClosed passed43
def ck44 : Key := ⟨149504,91,[149503, 33023, 8191, 31, 3, 127, 13183, 131071]⟩
def cl44 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part44 : Market.Rebate.Parts := eval% proposeParts ck44 cl44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed44 : Market.Rebate.Checked pool (cache cl44) part44 := verifyParts _ _
theorem done44 : Dead ck44.N ck44.t ck44.O := stitch ck44 cl44 part44 nilClosed passed44
def ck45 : Key := ⟨131072,80,[131071, 13183, 127, 3, 31, 73, 8191, 33023]⟩
def cl45 : List Key := [ck41,ck42,ck43,ck44]
set_option maxRecDepth 131072 in
noncomputable def part45 : Market.Rebate.Parts := eval% proposeParts ck45 cl45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed45 : Market.Rebate.Checked pool (cache cl45) part45 := verifyParts _ _
theorem done45 : Dead ck45.N ck45.t ck45.O := stitch ck45 cl45 part45 (pushClosed done41 (pushClosed done42 (pushClosed done43 (pushClosed done44 nilClosed)))) passed45
def ck46 : Key := ⟨33024,63,[33023, 8191, 73, 31, 3, 127, 13183]⟩
def cl46 : List Key := [ck45]
set_option maxRecDepth 131072 in
noncomputable def part46 : Market.Rebate.Parts := eval% proposeParts ck46 cl46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed46 : Market.Rebate.Checked pool (cache cl46) part46 := verifyParts _ _
theorem done46 : Dead ck46.N ck46.t ck46.O := stitch ck46 cl46 part46 (pushClosed done45 nilClosed) passed46
def ck47 : Key := ⟨316392,87,[316391, 131071, 127, 31, 43, 28031, 262111]⟩
def cl47 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part47 : Market.Rebate.Parts := eval% proposeParts ck47 cl47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed47 : Market.Rebate.Checked pool (cache cl47) part47 := verifyParts _ _
theorem done47 : Dead ck47.N ck47.t ck47.O := stitch ck47 cl47 part47 nilClosed passed47
def ck48 : Key := ⟨262112,84,[262111, 28031, 43, 31, 3, 127, 13183, 131071]⟩
def cl48 : List Key := [ck47]
set_option maxRecDepth 131072 in
noncomputable def part48 : Market.Rebate.Parts := eval% proposeParts ck48 cl48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed48 : Market.Rebate.Checked pool (cache cl48) part48 := verifyParts _ _
theorem done48 : Dead ck48.N ck48.t ck48.O := stitch ck48 cl48 part48 (pushClosed done47 nilClosed) passed48
def ck49 : Key := ⟨3047412,114,[3047411, 131071, 13183, 127, 43, 8191, 28031, 1048573]⟩
def cl49 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part49 : Market.Rebate.Parts := eval% proposeParts ck49 cl49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed49 : Market.Rebate.Checked pool (cache cl49) part49 := verifyParts _ _
theorem done49 : Dead ck49.N ck49.t ck49.O := stitch ck49 cl49 part49 nilClosed passed49
def ck50 : Key := ⟨1048574,112,[1048573, 253951, 28031, 8191, 43, 3, 127, 13183, 131071]⟩
def cl50 : List Key := [ck49]
set_option maxRecDepth 131072 in
noncomputable def part50 : Market.Rebate.Parts := eval% proposeParts ck50 cl50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed50 : Market.Rebate.Checked pool (cache cl50) part50 := verifyParts _ _
theorem done50 : Dead ck50.N ck50.t ck50.O := stitch ck50 cl50 part50 (pushClosed done49 nilClosed) passed50
def ck51 : Key := ⟨4194272,123,[4194271, 524287, 13183, 127, 3, 43, 28031, 253951, 1048447]⟩
def cl51 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part51 : Market.Rebate.Parts := eval% proposeParts ck51 cl51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed51 : Market.Rebate.Checked pool (cache cl51) part51 := verifyParts _ _
theorem done51 : Dead ck51.N ck51.t ck51.O := stitch ck51 cl51 part51 nilClosed passed51
def ck52 : Key := ⟨3145722,119,[3145721, 131071, 13183, 127, 43, 28031, 253951, 1048447]⟩
def cl52 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part52 : Market.Rebate.Parts := eval% proposeParts ck52 cl52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed52 : Market.Rebate.Checked pool (cache cl52) part52 := verifyParts _ _
theorem done52 : Dead ck52.N ck52.t ck52.O := stitch ck52 cl52 part52 nilClosed passed52
def ck53 : Key := ⟨3047412,120,[3047411, 524287, 131071, 13183, 127, 43, 28031, 1048447]⟩
def cl53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part53 : Market.Rebate.Parts := eval% proposeParts ck53 cl53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed53 : Market.Rebate.Checked pool (cache cl53) part53 := verifyParts _ _
theorem done53 : Dead ck53.N ck53.t ck53.O := stitch ck53 cl53 part53 nilClosed passed53
def ck54 : Key := ⟨1048448,118,[1048447, 253951, 28031, 43, 3, 127, 13183, 131071, 524287]⟩
def cl54 : List Key := [ck51,ck52,ck53]
set_option maxRecDepth 131072 in
noncomputable def part54 : Market.Rebate.Parts := eval% proposeParts ck54 cl54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed54 : Market.Rebate.Checked pool (cache cl54) part54 := verifyParts _ _
theorem done54 : Dead ck54.N ck54.t ck54.O := stitch ck54 cl54 part54 (pushClosed done51 (pushClosed done52 (pushClosed done53 nilClosed))) passed54
def ck55 : Key := ⟨524288,111,[524287, 131071, 13183, 127, 3, 43, 8191, 28031, 253951]⟩
def cl55 : List Key := [ck50,ck54]
set_option maxRecDepth 131072 in
noncomputable def part55 : Market.Rebate.Parts := eval% proposeParts ck55 cl55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed55 : Market.Rebate.Checked pool (cache cl55) part55 := verifyParts _ _
theorem done55 : Dead ck55.N ck55.t ck55.O := stitch ck55 cl55 part55 (pushClosed done50 (pushClosed done54 nilClosed)) passed55
def ck56 : Key := ⟨253952,92,[253951, 28031, 8191, 43, 3, 127, 13183, 131071]⟩
def cl56 : List Key := [ck55]
set_option maxRecDepth 131072 in
noncomputable def part56 : Market.Rebate.Parts := eval% proposeParts ck56 cl56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed56 : Market.Rebate.Checked pool (cache cl56) part56 := verifyParts _ _
theorem done56 : Dead ck56.N ck56.t ck56.O := stitch ck56 cl56 part56 (pushClosed done55 nilClosed) passed56
def ck57 : Key := ⟨131072,79,[131071, 13183, 127, 3, 31, 43, 8191, 28031]⟩
def cl57 : List Key := [ck48,ck56]
set_option maxRecDepth 131072 in
noncomputable def part57 : Market.Rebate.Parts := eval% proposeParts ck57 cl57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed57 : Market.Rebate.Checked pool (cache cl57) part57 := verifyParts _ _
theorem done57 : Dead ck57.N ck57.t ck57.O := stitch ck57 cl57 part57 (pushClosed done48 (pushClosed done56 nilClosed)) passed57
def ck58 : Key := ⟨28032,62,[28031, 8191, 43, 31, 3, 127, 13183]⟩
def cl58 : List Key := [ck57]
set_option maxRecDepth 131072 in
noncomputable def part58 : Market.Rebate.Parts := eval% proposeParts ck58 cl58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed58 : Market.Rebate.Checked pool (cache cl58) part58 := verifyParts _ _
theorem done58 : Dead ck58.N ck58.t ck58.O := stitch ck58 cl58 part58 (pushClosed done57 nilClosed) passed58
def ck59 : Key := ⟨131072,75,[131071, 13183, 127, 3, 3, 31, 8191, 25111]⟩
def cl59 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part59 : Market.Rebate.Parts := eval% proposeParts ck59 cl59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed59 : Market.Rebate.Checked pool (cache cl59) part59 := verifyParts _ _
theorem done59 : Dead ck59.N ck59.t ck59.O := stitch ck59 cl59 part59 nilClosed passed59
def ck60 : Key := ⟨25112,58,[25111, 8191, 31, 3, 3, 127, 13183]⟩
def cl60 : List Key := [ck59]
set_option maxRecDepth 131072 in
noncomputable def part60 : Market.Rebate.Parts := eval% proposeParts ck60 cl60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed60 : Market.Rebate.Checked pool (cache cl60) part60 := verifyParts _ _
theorem done60 : Dead ck60.N ck60.t ck60.O := stitch ck60 cl60 part60 (pushClosed done59 nilClosed) passed60
def ck61 : Key := ⟨21024,60,[21023, 8191, 43, 31, 127, 13183]⟩
def cl61 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part61 : Market.Rebate.Parts := eval% proposeParts ck61 cl61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed61 : Market.Rebate.Checked pool (cache cl61) part61 := verifyParts _ _
theorem done61 : Dead ck61.N ck61.t ck61.O := stitch ck61 cl61 part61 nilClosed passed61
def ck62 : Key := ⟨13184,55,[13183, 127, 3, 3, 31, 43, 73, 8191]⟩
def cl62 : List Key := [ck39,ck46,ck58,ck60,ck61]
set_option maxRecDepth 131072 in
noncomputable def part62 : Market.Rebate.Parts := eval% proposeParts ck62 cl62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed62 : Market.Rebate.Checked pool (cache cl62) part62 := verifyParts _ _
theorem done62 : Dead ck62.N ck62.t ck62.O := stitch ck62 cl62 part62 (pushClosed done39 (pushClosed done46 (pushClosed done58 (pushClosed done60 (pushClosed done61 nilClosed))))) passed62
def ck63 : Key := ⟨11904,55,[11903, 127, 3, 43, 103, 73, 8191]⟩
def cl63 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part63 : Market.Rebate.Parts := eval% proposeParts ck63 cl63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed63 : Market.Rebate.Checked pool (cache cl63) part63 := verifyParts _ _
theorem done63 : Dead ck63.N ck63.t ck63.O := stitch ck63 cl63 part63 nilClosed passed63
def ck64 : Key := ⟨195072,80,[195071, 85303, 8191, 73, 103, 3, 131071]⟩
def cl64 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part64 : Market.Rebate.Parts := eval% proposeParts ck64 cl64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed64 : Market.Rebate.Checked pool (cache cl64) part64 := verifyParts _ _
theorem done64 : Dead ck64.N ck64.t ck64.O := stitch ck64 cl64 part64 nilClosed passed64
def ck65 : Key := ⟨131072,71,[131071, 127, 3, 3, 103, 73, 8191, 85303]⟩
def cl65 : List Key := [ck64]
set_option maxRecDepth 131072 in
noncomputable def part65 : Market.Rebate.Parts := eval% proposeParts ck65 cl65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed65 : Market.Rebate.Checked pool (cache cl65) part65 := verifyParts _ _
theorem done65 : Dead ck65.N ck65.t ck65.O := stitch ck65 cl65 part65 (pushClosed done64 nilClosed) passed65
def ck66 : Key := ⟨74168,54,[74167, 8191, 103, 3, 3, 10663]⟩
def cl66 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part66 : Market.Rebate.Parts := eval% proposeParts ck66 cl66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed66 : Market.Rebate.Checked pool (cache cl66) part66 := verifyParts _ _
theorem done66 : Dead ck66.N ck66.t ck66.O := stitch ck66 cl66 part66 nilClosed passed66
def ck67 : Key := ⟨63978,52,[63977, 8191, 73, 103, 3, 127]⟩
def cl67 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part67 : Market.Rebate.Parts := eval% proposeParts ck67 cl67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed67 : Market.Rebate.Checked pool (cache cl67) part67 := verifyParts _ _
theorem done67 : Dead ck67.N ck67.t ck67.O := stitch ck67 cl67 part67 nilClosed passed67
def ck68 : Key := ⟨48768,58,[48767, 8191, 73, 103, 3, 10663]⟩
def cl68 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part68 : Market.Rebate.Parts := eval% proposeParts ck68 cl68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed68 : Market.Rebate.Checked pool (cache cl68) part68 := verifyParts _ _
theorem done68 : Dead ck68.N ck68.t ck68.O := stitch ck68 cl68 part68 nilClosed passed68
def ck69 : Key := ⟨10664,51,[10663, 127, 3, 3, 103, 73, 8191]⟩
def cl69 : List Key := [ck65,ck66,ck67,ck68]
set_option maxRecDepth 131072 in
noncomputable def part69 : Market.Rebate.Parts := eval% proposeParts ck69 cl69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed69 : Market.Rebate.Checked pool (cache cl69) part69 := verifyParts _ _
theorem done69 : Dead ck69.N ck69.t ck69.O := stitch ck69 cl69 part69 (pushClosed done65 (pushClosed done66 (pushClosed done67 (pushClosed done68 nilClosed)))) passed69
def ck70 : Key := ⟨195072,90,[195071, 131071, 8191, 43, 31, 9887, 149503]⟩
def cl70 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part70 : Market.Rebate.Parts := eval% proposeParts ck70 cl70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed70 : Market.Rebate.Checked pool (cache cl70) part70 := verifyParts _ _
theorem done70 : Dead ck70.N ck70.t ck70.O := stitch ck70 cl70 part70 nilClosed passed70
def ck71 : Key := ⟨149504,81,[149503, 9887, 127, 3, 31, 43, 8191, 131071]⟩
def cl71 : List Key := [ck70]
set_option maxRecDepth 131072 in
noncomputable def part71 : Market.Rebate.Parts := eval% proposeParts ck71 cl71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed71 : Market.Rebate.Checked pool (cache cl71) part71 := verifyParts _ _
theorem done71 : Dead ck71.N ck71.t ck71.O := stitch ck71 cl71 part71 (pushClosed done70 nilClosed) passed71
def ck72 : Key := ⟨100448,58,[100447, 8191, 31, 3, 127, 9887]⟩
def cl72 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part72 : Market.Rebate.Parts := eval% proposeParts ck72 cl72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed72 : Market.Rebate.Checked pool (cache cl72) part72 := verifyParts _ _
theorem done72 : Dead ck72.N ck72.t ck72.O := stitch ck72 cl72 part72 nilClosed passed72
def ck73 : Key := ⟨131072,73,[131071, 9887, 3, 31, 43, 8191, 74167]⟩
def cl73 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part73 : Market.Rebate.Parts := eval% proposeParts ck73 cl73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed73 : Market.Rebate.Checked pool (cache cl73) part73 := verifyParts _ _
theorem done73 : Dead ck73.N ck73.t ck73.O := stitch ck73 cl73 part73 nilClosed passed73
def ck74 : Key := ⟨63488,64,[63487, 8191, 73, 43, 3, 127, 9887]⟩
def cl74 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part74 : Market.Rebate.Parts := eval% proposeParts ck74 cl74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed74 : Market.Rebate.Checked pool (cache cl74) part74 := verifyParts _ _
theorem done74 : Dead ck74.N ck74.t ck74.O := stitch ck74 cl74 part74 nilClosed passed74
def ck75 : Key := ⟨9888,53,[9887, 127, 3, 31, 43, 73, 8191]⟩
def cl75 : List Key := [ck71,ck72,ck73,ck74]
set_option maxRecDepth 131072 in
noncomputable def part75 : Market.Rebate.Parts := eval% proposeParts ck75 cl75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed75 : Market.Rebate.Checked pool (cache cl75) part75 := verifyParts _ _
theorem done75 : Dead ck75.N ck75.t ck75.O := stitch ck75 cl75 part75 (pushClosed done71 (pushClosed done72 (pushClosed done73 (pushClosed done74 nilClosed)))) passed75
def ck76 : Key := ⟨210944,66,[210943, 8191, 43, 31, 3, 3, 127, 9343]⟩
def cl76 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part76 : Market.Rebate.Parts := eval% proposeParts ck76 cl76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed76 : Market.Rebate.Checked pool (cache cl76) part76 := verifyParts _ _
theorem done76 : Dead ck76.N ck76.t ck76.O := stitch ck76 cl76 part76 nilClosed passed76
def ck77 : Key := ⟨156972,57,[156971, 8191, 43, 31, 3, 9343]⟩
def cl77 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part77 : Market.Rebate.Parts := eval% proposeParts ck77 cl77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed77 : Market.Rebate.Checked pool (cache cl77) part77 := verifyParts _ _
theorem done77 : Dead ck77.N ck77.t ck77.O := stitch ck77 cl77 part77 nilClosed passed77
def ck78 : Key := ⟨524222,78,[524221, 131071, 103, 43, 31, 3, 3, 127, 9343]⟩
def cl78 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part78 : Market.Rebate.Parts := eval% proposeParts ck78 cl78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed78 : Market.Rebate.Checked pool (cache cl78) part78 := verifyParts _ _
theorem done78 : Dead ck78.N ck78.t ck78.O := stitch ck78 cl78 part78 nilClosed passed78
def ck79 : Key := ⟨294912,92,[294911, 131071, 103, 43, 31, 127, 9343, 262111]⟩
def cl79 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part79 : Market.Rebate.Parts := eval% proposeParts ck79 cl79
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed79 : Market.Rebate.Checked pool (cache cl79) part79 := verifyParts _ _
theorem done79 : Dead ck79.N ck79.t ck79.O := stitch ck79 cl79 part79 nilClosed passed79
def ck80 : Key := ⟨262128,81,[262127, 131071, 103, 31, 3, 9343, 262111]⟩
def cl80 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part80 : Market.Rebate.Parts := eval% proposeParts ck80 cl80
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed80 : Market.Rebate.Checked pool (cache cl80) part80 := verifyParts _ _
theorem done80 : Dead ck80.N ck80.t ck80.O := stitch ck80 cl80 part80 nilClosed passed80
def ck81 : Key := ⟨262112,77,[262111, 9343, 127, 3, 3, 31, 43, 103, 131071]⟩
def cl81 : List Key := [ck78,ck79,ck80]
set_option maxRecDepth 131072 in
noncomputable def part81 : Market.Rebate.Parts := eval% proposeParts ck81 cl81
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed81 : Market.Rebate.Checked pool (cache cl81) part81 := verifyParts _ _
theorem done81 : Dead ck81.N ck81.t ck81.O := stitch ck81 cl81 part81 (pushClosed done78 (pushClosed done79 (pushClosed done80 nilClosed))) passed81
def ck82 : Key := ⟨524288,104,[524287, 131071, 8191, 103, 43, 3, 3, 127, 9343, 253951]⟩
def cl82 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part82 : Market.Rebate.Parts := eval% proposeParts ck82 cl82
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed82 : Market.Rebate.Checked pool (cache cl82) part82 := verifyParts _ _
theorem done82 : Dead ck82.N ck82.t ck82.O := stitch ck82 cl82 part82 nilClosed passed82
def ck83 : Key := ⟨786432,123,[786431, 507901, 131071, 8191, 103, 43, 3, 127, 9343, 524287]⟩
def cl83 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part83 : Market.Rebate.Parts := eval% proposeParts ck83 cl83
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed83 : Market.Rebate.Checked pool (cache cl83) part83 := verifyParts _ _
theorem done83 : Dead ck83.N ck83.t ck83.O := stitch ck83 cl83 part83 nilClosed passed83
def ck84 : Key := ⟨699008,112,[699007, 507901, 131071, 8191, 103, 3, 3, 9343, 524287]⟩
def cl84 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part84 : Market.Rebate.Parts := eval% proposeParts ck84 cl84
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed84 : Market.Rebate.Checked pool (cache cl84) part84 := verifyParts _ _
theorem done84 : Dead ck84.N ck84.t ck84.O := stitch ck84 cl84 part84 nilClosed passed84
def ck85 : Key := ⟨566912,112,[566911, 507901, 131071, 8191, 3, 3, 127, 9343, 524287]⟩
def cl85 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part85 : Market.Rebate.Parts := eval% proposeParts ck85 cl85
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed85 : Market.Rebate.Checked pool (cache cl85) part85 := verifyParts _ _
theorem done85 : Dead ck85.N ck85.t ck85.O := stitch ck85 cl85 part85 nilClosed passed85
def ck86 : Key := ⟨528384,117,[528383, 507901, 131071, 8191, 103, 3, 127, 9343, 524287]⟩
def cl86 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part86 : Market.Rebate.Parts := eval% proposeParts ck86 cl86
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed86 : Market.Rebate.Checked pool (cache cl86) part86 := verifyParts _ _
theorem done86 : Dead ck86.N ck86.t ck86.O := stitch ck86 cl86 part86 nilClosed passed86
def ck87 : Key := ⟨294912,100,[294911, 131071, 8191, 103, 43, 127, 9343, 253951]⟩
def cl87 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part87 : Market.Rebate.Parts := eval% proposeParts ck87 cl87
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed87 : Market.Rebate.Checked pool (cache cl87) part87 := verifyParts _ _
theorem done87 : Dead ck87.N ck87.t ck87.O := stitch ck87 cl87 part87 nilClosed passed87
def ck88 : Key := ⟨262128,89,[262127, 131071, 8191, 103, 3, 9343, 253951]⟩
def cl88 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part88 : Market.Rebate.Parts := eval% proposeParts ck88 cl88
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed88 : Market.Rebate.Checked pool (cache cl88) part88 := verifyParts _ _
theorem done88 : Dead ck88.N ck88.t ck88.O := stitch ck88 cl88 part88 nilClosed passed88
def ck89 : Key := ⟨803498,110,[803497, 262111, 131071, 103, 3, 3, 127, 253951, 524287]⟩
def cl89 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part89 : Market.Rebate.Parts := eval% proposeParts ck89 cl89
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed89 : Market.Rebate.Checked pool (cache cl89) part89 := verifyParts _ _
theorem done89 : Dead ck89.N ck89.t ck89.O := stitch ck89 cl89 part89 nilClosed passed89
def ck90 : Key := ⟨786432,127,[786431, 262111, 131071, 103, 43, 3, 127, 9343, 253951, 524287]⟩
def cl90 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part90 : Market.Rebate.Parts := eval% proposeParts ck90 cl90
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed90 : Market.Rebate.Checked pool (cache cl90) part90 := verifyParts _ _
theorem done90 : Dead ck90.N ck90.t ck90.O := stitch ck90 cl90 part90 nilClosed passed90
def ck91 : Key := ⟨780288,120,[780287, 262111, 131071, 103, 43, 3, 9343, 253951, 524287]⟩
def cl91 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part91 : Market.Rebate.Parts := eval% proposeParts ck91 cl91
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed91 : Market.Rebate.Checked pool (cache cl91) part91 := verifyParts _ _
theorem done91 : Dead ck91.N ck91.t ck91.O := stitch ck91 cl91 part91 nilClosed passed91
def ck92 : Key := ⟨699008,116,[699007, 262111, 131071, 103, 3, 3, 9343, 253951, 524287]⟩
def cl92 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part92 : Market.Rebate.Parts := eval% proposeParts ck92 cl92
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed92 : Market.Rebate.Checked pool (cache cl92) part92 := verifyParts _ _
theorem done92 : Dead ck92.N ck92.t ck92.O := stitch ck92 cl92 part92 nilClosed passed92
def ck93 : Key := ⟨566912,116,[566911, 262111, 131071, 3, 3, 127, 9343, 253951, 524287]⟩
def cl93 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part93 : Market.Rebate.Parts := eval% proposeParts ck93 cl93
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed93 : Market.Rebate.Checked pool (cache cl93) part93 := verifyParts _ _
theorem done93 : Dead ck93.N ck93.t ck93.O := stitch ck93 cl93 part93 nilClosed passed93
def ck94 : Key := ⟨528384,121,[528383, 262111, 131071, 103, 3, 127, 9343, 253951, 524287]⟩
def cl94 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part94 : Market.Rebate.Parts := eval% proposeParts ck94 cl94
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed94 : Market.Rebate.Checked pool (cache cl94) part94 := verifyParts _ _
theorem done94 : Dead ck94.N ck94.t ck94.O := stitch ck94 cl94 part94 nilClosed passed94
def ck95 : Key := ⟨16777184,115,[16777183, 524221, 253951, 9343, 127, 3, 3, 43, 103, 131071]⟩
def cl95 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part95 : Market.Rebate.Parts := eval% proposeParts ck95 cl95
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed95 : Market.Rebate.Checked pool (cache cl95) part95 := verifyParts _ _
theorem done95 : Dead ck95.N ck95.t ck95.O := stitch ck95 cl95 part95 nilClosed passed95
def ck96 : Key := ⟨524288,110,[524287, 131071, 103, 43, 3, 3, 127, 9343, 253951, 524221]⟩
def cl96 : List Key := [ck95]
set_option maxRecDepth 131072 in
noncomputable def part96 : Market.Rebate.Parts := eval% proposeParts ck96 cl96
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed96 : Market.Rebate.Checked pool (cache cl96) part96 := verifyParts _ _
theorem done96 : Dead ck96.N ck96.t ck96.O := stitch ck96 cl96 part96 (pushClosed done95 nilClosed) passed96
def ck97 : Key := ⟨524222,91,[524221, 253951, 9343, 127, 3, 3, 43, 103, 131071]⟩
def cl97 : List Key := [ck96]
set_option maxRecDepth 131072 in
noncomputable def part97 : Market.Rebate.Parts := eval% proposeParts ck97 cl97
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed97 : Market.Rebate.Checked pool (cache cl97) part97 := verifyParts _ _
theorem done97 : Dead ck97.N ck97.t ck97.O := stitch ck97 cl97 part97 (pushClosed done96 nilClosed) passed97
def ck98 : Key := ⟨67108352,119,[67108351, 507901, 9343, 127, 3, 3, 43, 103, 262111, 524287]⟩
def cl98 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part98 : Market.Rebate.Parts := eval% proposeParts ck98 cl98
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed98 : Market.Rebate.Checked pool (cache cl98) part98 := verifyParts _ _
theorem done98 : Dead ck98.N ck98.t ck98.O := stitch ck98 cl98 part98 nilClosed passed98
def ck99 : Key := ⟨799014912,150,[799014911, 524287, 262111, 131071, 43, 3, 9343, 507901, 54001663]⟩
def cl99 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part99 : Market.Rebate.Parts := eval% proposeParts ck99 cl99
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed99 : Market.Rebate.Checked pool (cache cl99) part99 := verifyParts _ _
theorem done99 : Dead ck99.N ck99.t ck99.O := stitch ck99 cl99 part99 nilClosed passed99
def ck100 : Key := ⟨798914328,132,[798914327, 524287, 131071, 43, 3, 9343, 507901, 54001663]⟩
def cl100 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part100 : Market.Rebate.Parts := eval% proposeParts ck100 cl100
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed100 : Market.Rebate.Checked pool (cache cl100) part100 := verifyParts _ _
theorem done100 : Dead ck100.N ck100.t ck100.O := stitch ck100 cl100 part100 nilClosed passed100
def ck101 : Key := ⟨54001664,129,[54001663, 507901, 9343, 127, 3, 3, 43, 131071, 262111, 524287]⟩
def cl101 : List Key := [ck99,ck100]
set_option maxRecDepth 131072 in
noncomputable def part101 : Market.Rebate.Parts := eval% proposeParts ck101 cl101
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed101 : Market.Rebate.Checked pool (cache cl101) part101 := verifyParts _ _
theorem done101 : Dead ck101.N ck101.t ck101.O := stitch ck101 cl101 part101 (pushClosed done99 (pushClosed done100 nilClosed)) passed101
def ck102 : Key := ⟨524288,110,[524287, 262111, 131071, 103, 43, 3, 3, 127, 9343, 507901]⟩
def cl102 : List Key := [ck98,ck101]
set_option maxRecDepth 131072 in
noncomputable def part102 : Market.Rebate.Parts := eval% proposeParts ck102 cl102
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed102 : Market.Rebate.Checked pool (cache cl102) part102 := verifyParts _ _
theorem done102 : Dead ck102.N ck102.t ck102.O := stitch ck102 cl102 part102 (pushClosed done98 (pushClosed done101 nilClosed)) passed102
def ck103 : Key := ⟨524222,92,[524221, 131071, 103, 43, 3, 3, 127, 9343, 507901]⟩
def cl103 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part103 : Market.Rebate.Parts := eval% proposeParts ck103 cl103
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed103 : Market.Rebate.Checked pool (cache cl103) part103 := verifyParts _ _
theorem done103 : Dead ck103.N ck103.t ck103.O := stitch ck103 cl103 part103 nilClosed passed103
def ck104 : Key := ⟨507902,91,[507901, 9343, 127, 3, 3, 43, 103, 131071, 262111]⟩
def cl104 : List Key := [ck102,ck103]
set_option maxRecDepth 131072 in
noncomputable def part104 : Market.Rebate.Parts := eval% proposeParts ck104 cl104
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed104 : Market.Rebate.Checked pool (cache cl104) part104 := verifyParts _ _
theorem done104 : Dead ck104.N ck104.t ck104.O := stitch ck104 cl104 part104 (pushClosed done102 (pushClosed done103 nilClosed)) passed104
def ck105 : Key := ⟨294912,105,[294911, 253951, 9343, 127, 43, 103, 131071, 262111]⟩
def cl105 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part105 : Market.Rebate.Parts := eval% proposeParts ck105 cl105
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed105 : Market.Rebate.Checked pool (cache cl105) part105 := verifyParts _ _
theorem done105 : Dead ck105.N ck105.t ck105.O := stitch ck105 cl105 part105 nilClosed passed105
def ck106 : Key := ⟨262112,90,[262111, 131071, 103, 43, 3, 3, 127, 9343, 253951]⟩
def cl106 : List Key := [ck89,ck90,ck91,ck92,ck93,ck94,ck97,ck104,ck105]
set_option maxRecDepth 131072 in
noncomputable def part106 : Market.Rebate.Parts := eval% proposeParts ck106 cl106
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed106 : Market.Rebate.Checked pool (cache cl106) part106 := verifyParts _ _
theorem done106 : Dead ck106.N ck106.t ck106.O := stitch ck106 cl106 part106 (pushClosed done89 (pushClosed done90 (pushClosed done91 (pushClosed done92 (pushClosed done93 (pushClosed done94 (pushClosed done97 (pushClosed done104 (pushClosed done105 nilClosed))))))))) passed106
def ck107 : Key := ⟨253952,85,[253951, 9343, 127, 3, 3, 43, 103, 8191, 131071]⟩
def cl107 : List Key := [ck82,ck83,ck84,ck85,ck86,ck87,ck88,ck106]
set_option maxRecDepth 131072 in
noncomputable def part107 : Market.Rebate.Parts := eval% proposeParts ck107 cl107
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed107 : Market.Rebate.Checked pool (cache cl107) part107 := verifyParts _ _
theorem done107 : Dead ck107.N ck107.t ck107.O := stitch ck107 cl107 part107 (pushClosed done82 (pushClosed done83 (pushClosed done84 (pushClosed done85 (pushClosed done86 (pushClosed done87 (pushClosed done88 (pushClosed done106 nilClosed)))))))) passed107
def ck108 : Key := ⟨338582,84,[338581, 131071, 8191, 3, 3, 9343, 210943]⟩
def cl108 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part108 : Market.Rebate.Parts := eval% proposeParts ck108 cl108
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed108 : Market.Rebate.Checked pool (cache cl108) part108 := verifyParts _ _
theorem done108 : Dead ck108.N ck108.t ck108.O := stitch ck108 cl108 part108 nilClosed passed108
def ck109 : Key := ⟨524222,89,[524221, 210943, 9343, 127, 3, 3, 31, 43, 131071]⟩
def cl109 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part109 : Market.Rebate.Parts := eval% proposeParts ck109 cl109
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed109 : Market.Rebate.Checked pool (cache cl109) part109 := verifyParts _ _
theorem done109 : Dead ck109.N ck109.t ck109.O := stitch ck109 cl109 part109 nilClosed passed109
def ck110 : Key := ⟨262112,88,[262111, 131071, 43, 31, 3, 3, 127, 9343, 210943]⟩
def cl110 : List Key := [ck109]
set_option maxRecDepth 131072 in
noncomputable def part110 : Market.Rebate.Parts := eval% proposeParts ck110 cl110
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed110 : Market.Rebate.Checked pool (cache cl110) part110 := verifyParts _ _
theorem done110 : Dead ck110.N ck110.t ck110.O := stitch ck110 cl110 part110 (pushClosed done109 nilClosed) passed110
def ck111 : Key := ⟨780288,107,[780287, 210943, 9343, 3, 43, 8191, 131071, 253951]⟩
def cl111 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part111 : Market.Rebate.Parts := eval% proposeParts ck111 cl111
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed111 : Market.Rebate.Checked pool (cache cl111) part111 := verifyParts _ _
theorem done111 : Dead ck111.N ck111.t ck111.O := stitch ck111 cl111 part111 nilClosed passed111
def ck112 : Key := ⟨699008,103,[699007, 210943, 9343, 3, 3, 8191, 131071, 253951]⟩
def cl112 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part112 : Market.Rebate.Parts := eval% proposeParts ck112 cl112
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed112 : Market.Rebate.Checked pool (cache cl112) part112 := verifyParts _ _
theorem done112 : Dead ck112.N ck112.t ck112.O := stitch ck112 cl112 part112 nilClosed passed112
def ck113 : Key := ⟨1048574,116,[1048573, 253951, 131071, 8191, 43, 3, 3, 127, 9343, 210943]⟩
def cl113 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part113 : Market.Rebate.Parts := eval% proposeParts ck113 cl113
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed113 : Market.Rebate.Checked pool (cache cl113) part113 := verifyParts _ _
theorem done113 : Dead ck113.N ck113.t ck113.O := stitch ck113 cl113 part113 nilClosed passed113
def ck114 : Key := ⟨1048448,122,[1048447, 253951, 131071, 43, 3, 3, 127, 9343, 210943, 524287]⟩
def cl114 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part114 : Market.Rebate.Parts := eval% proposeParts ck114 cl114
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed114 : Market.Rebate.Checked pool (cache cl114) part114 := verifyParts _ _
theorem done114 : Dead ck114.N ck114.t ck114.O := stitch ck114 cl114 part114 nilClosed passed114
def ck115 : Key := ⟨524288,115,[524287, 210943, 9343, 127, 3, 3, 43, 8191, 131071, 253951]⟩
def cl115 : List Key := [ck113,ck114]
set_option maxRecDepth 131072 in
noncomputable def part115 : Market.Rebate.Parts := eval% proposeParts ck115 cl115
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed115 : Market.Rebate.Checked pool (cache cl115) part115 := verifyParts _ _
theorem done115 : Dead ck115.N ck115.t ck115.O := stitch ck115 cl115 part115 (pushClosed done113 (pushClosed done114 nilClosed)) passed115
def ck116 : Key := ⟨507902,97,[507901, 210943, 9343, 127, 3, 3, 43, 8191, 131071]⟩
def cl116 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part116 : Market.Rebate.Parts := eval% proposeParts ck116 cl116
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed116 : Market.Rebate.Checked pool (cache cl116) part116 := verifyParts _ _
theorem done116 : Dead ck116.N ck116.t ck116.O := stitch ck116 cl116 part116 nilClosed passed116
def ck117 : Key := ⟨253952,96,[253951, 131071, 8191, 43, 3, 3, 127, 9343, 210943]⟩
def cl117 : List Key := [ck111,ck112,ck115,ck116]
set_option maxRecDepth 131072 in
noncomputable def part117 : Market.Rebate.Parts := eval% proposeParts ck117 cl117
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed117 : Market.Rebate.Checked pool (cache cl117) part117 := verifyParts _ _
theorem done117 : Dead ck117.N ck117.t ck117.O := stitch ck117 cl117 part117 (pushClosed done111 (pushClosed done112 (pushClosed done115 (pushClosed done116 nilClosed)))) passed117
def ck118 : Key := ⟨210944,83,[210943, 9343, 127, 3, 3, 31, 43, 8191, 131071]⟩
def cl118 : List Key := [ck108,ck110,ck117]
set_option maxRecDepth 131072 in
noncomputable def part118 : Market.Rebate.Parts := eval% proposeParts ck118 cl118
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed118 : Market.Rebate.Checked pool (cache cl118) part118 := verifyParts _ _
theorem done118 : Dead ck118.N ck118.t ck118.O := stitch ck118 cl118 part118 (pushClosed done108 (pushClosed done110 (pushClosed done117 nilClosed))) passed118
def ck119 : Key := ⟨33554168,124,[33554167, 524287, 9343, 127, 3, 43, 103, 3145327, 8126431]⟩
def cl119 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part119 : Market.Rebate.Parts := eval% proposeParts ck119 cl119
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed119 : Market.Rebate.Checked pool (cache cl119) part119 := verifyParts _ _
theorem done119 : Dead ck119.N ck119.t ck119.O := stitch ck119 cl119 part119 nilClosed passed119
def ck120 : Key := ⟨3145328,111,[3145327, 253951, 131071, 103, 43, 3, 127, 9343, 524287]⟩
def cl120 : List Key := [ck119]
set_option maxRecDepth 131072 in
noncomputable def part120 : Market.Rebate.Parts := eval% proposeParts ck120 cl120
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed120 : Market.Rebate.Checked pool (cache cl120) part120 := verifyParts _ _
theorem done120 : Dead ck120.N ck120.t ck120.O := stitch ck120 cl120 part120 (pushClosed done119 nilClosed) passed120
def ck121 : Key := ⟨253952,88,[253951, 131071, 103, 43, 3, 127, 9343, 196583]⟩
def cl121 : List Key := [ck120]
set_option maxRecDepth 131072 in
noncomputable def part121 : Market.Rebate.Parts := eval% proposeParts ck121 cl121
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed121 : Market.Rebate.Checked pool (cache cl121) part121 := verifyParts _ _
theorem done121 : Dead ck121.N ck121.t ck121.O := stitch ck121 cl121 part121 (pushClosed done120 nilClosed) passed121
def ck122 : Key := ⟨507902,95,[507901, 195071, 9343, 3, 43, 103, 8191, 131071]⟩
def cl122 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part122 : Market.Rebate.Parts := eval% proposeParts ck122 cl122
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed122 : Market.Rebate.Checked pool (cache cl122) part122 := verifyParts _ _
theorem done122 : Dead ck122.N ck122.t ck122.O := stitch ck122 cl122 part122 nilClosed passed122
def ck123 : Key := ⟨253952,94,[253951, 131071, 8191, 103, 43, 3, 9343, 195071]⟩
def cl123 : List Key := [ck122]
set_option maxRecDepth 131072 in
noncomputable def part123 : Market.Rebate.Parts := eval% proposeParts ck123 cl123
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed123 : Market.Rebate.Checked pool (cache cl123) part123 := verifyParts _ _
theorem done123 : Dead ck123.N ck123.t ck123.O := stitch ck123 cl123 part123 (pushClosed done122 nilClosed) passed123
def ck124 : Key := ⟨195072,81,[195071, 9343, 3, 31, 43, 103, 8191, 131071]⟩
def cl124 : List Key := [ck123]
set_option maxRecDepth 131072 in
noncomputable def part124 : Market.Rebate.Parts := eval% proposeParts ck124 cl124
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed124 : Market.Rebate.Checked pool (cache cl124) part124 := verifyParts _ _
theorem done124 : Dead ck124.N ck124.t ck124.O := stitch ck124 cl124 part124 (pushClosed done123 nilClosed) passed124
def ck125 : Key := ⟨156972,74,[156971, 9343, 3, 31, 43, 8191, 131071]⟩
def cl125 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part125 : Market.Rebate.Parts := eval% proposeParts ck125 cl125
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed125 : Market.Rebate.Checked pool (cache cl125) part125 := verifyParts _ _
theorem done125 : Dead ck125.N ck125.t ck125.O := stitch ck125 cl125 part125 nilClosed passed125
def ck126 : Key := ⟨131072,72,[131071, 8191, 103, 43, 31, 3, 3, 127, 9343]⟩
def cl126 : List Key := [ck81,ck107,ck118,ck121,ck124,ck125]
set_option maxRecDepth 131072 in
noncomputable def part126 : Market.Rebate.Parts := eval% proposeParts ck126 cl126
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed126 : Market.Rebate.Checked pool (cache cl126) part126 := verifyParts _ _
theorem done126 : Dead ck126.N ck126.t ck126.O := stitch ck126 cl126 part126 (pushClosed done81 (pushClosed done107 (pushClosed done118 (pushClosed done121 (pushClosed done124 (pushClosed done125 nilClosed)))))) passed126
def ck127 : Key := ⟨131064,58,[131063, 8191, 103, 31, 3, 9343]⟩
def cl127 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part127 : Market.Rebate.Parts := eval% proposeParts ck127 cl127
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed127 : Market.Rebate.Checked pool (cache cl127) part127 := verifyParts _ _
theorem done127 : Dead ck127.N ck127.t ck127.O := stitch ck127 cl127 part127 nilClosed passed127
def ck128 : Key := ⟨95232,65,[95231, 8191, 103, 43, 3, 127, 9343]⟩
def cl128 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part128 : Market.Rebate.Parts := eval% proposeParts ck128 cl128
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed128 : Market.Rebate.Checked pool (cache cl128) part128 := verifyParts _ _
theorem done128 : Dead ck128.N ck128.t ck128.O := stitch ck128 cl128 part128 nilClosed passed128
def ck129 : Key := ⟨79104,63,[79103, 8191, 43, 31, 3, 127, 9343]⟩
def cl129 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part129 : Market.Rebate.Parts := eval% proposeParts ck129 cl129
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed129 : Market.Rebate.Checked pool (cache cl129) part129 := verifyParts _ _
theorem done129 : Dead ck129.N ck129.t ck129.O := stitch ck129 cl129 part129 nilClosed passed129
def ck130 : Key := ⟨76632,58,[76631, 8191, 43, 3, 127, 9343]⟩
def cl130 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part130 : Market.Rebate.Parts := eval% proposeParts ck130 cl130
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed130 : Market.Rebate.Checked pool (cache cl130) part130 := verifyParts _ _
theorem done130 : Dead ck130.N ck130.t ck130.O := stitch ck130 cl130 part130 nilClosed passed130
def ck131 : Key := ⟨73728,68,[73727, 8191, 103, 43, 31, 127, 9343]⟩
def cl131 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part131 : Market.Rebate.Parts := eval% proposeParts ck131 cl131
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed131 : Market.Rebate.Checked pool (cache cl131) part131 := verifyParts _ _
theorem done131 : Dead ck131.N ck131.t ck131.O := stitch ck131 cl131 part131 nilClosed passed131
def ck132 : Key := ⟨66048,64,[66047, 8191, 103, 31, 3, 127, 9343]⟩
def cl132 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part132 : Market.Rebate.Parts := eval% proposeParts ck132 cl132
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed132 : Market.Rebate.Checked pool (cache cl132) part132 := verifyParts _ _
theorem done132 : Dead ck132.N ck132.t ck132.O := stitch ck132 cl132 part132 nilClosed passed132
def ck133 : Key := ⟨294912,81,[294911, 9343, 127, 43, 103, 8191, 63487]⟩
def cl133 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part133 : Market.Rebate.Parts := eval% proposeParts ck133 cl133
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed133 : Market.Rebate.Checked pool (cache cl133) part133 := verifyParts _ _
theorem done133 : Dead ck133.N ck133.t ck133.O := stitch ck133 cl133 part133 nilClosed passed133
def ck134 : Key := ⟨63488,66,[63487, 8191, 103, 43, 3, 3, 127, 9343]⟩
def cl134 : List Key := [ck133]
set_option maxRecDepth 131072 in
noncomputable def part134 : Market.Rebate.Parts := eval% proposeParts ck134 cl134
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed134 : Market.Rebate.Checked pool (cache cl134) part134 := verifyParts _ _
theorem done134 : Dead ck134.N ck134.t ck134.O := stitch ck134 cl134 part134 (pushClosed done133 nilClosed) passed134
def ck135 : Key := ⟨9344,55,[9343, 127, 3, 3, 31, 43, 103, 8191]⟩
def cl135 : List Key := [ck76,ck77,ck126,ck127,ck128,ck129,ck130,ck131,ck132,ck134]
set_option maxRecDepth 131072 in
noncomputable def part135 : Market.Rebate.Parts := eval% proposeParts ck135 cl135
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed135 : Market.Rebate.Checked pool (cache cl135) part135 := verifyParts _ _
theorem done135 : Dead ck135.N ck135.t ck135.O := stitch ck135 cl135 part135 (pushClosed done76 (pushClosed done77 (pushClosed done126 (pushClosed done127 (pushClosed done128 (pushClosed done129 (pushClosed done130 (pushClosed done131 (pushClosed done132 (pushClosed done134 nilClosed)))))))))) passed135
def ck136 : Key := ⟨8192,48,[8191, 73, 103, 43, 31, 3, 3, 127]⟩
def cl136 : List Key := [ck15,ck16,ck17,ck37,ck38,ck62,ck63,ck69,ck75,ck135]
set_option maxRecDepth 131072 in
noncomputable def part136 : Market.Rebate.Parts := eval% proposeParts ck136 cl136
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed136 : Market.Rebate.Checked pool (cache cl136) part136 := verifyParts _ _
theorem done136 : Dead ck136.N ck136.t ck136.O := stitch ck136 cl136 part136 (pushClosed done15 (pushClosed done16 (pushClosed done17 (pushClosed done37 (pushClosed done38 (pushClosed done62 (pushClosed done63 (pushClosed done69 (pushClosed done75 (pushClosed done135 nilClosed)))))))))) passed136
def ck137 : Key := ⟨7874,36,[7873, 73, 103, 43, 3, 3]⟩
def cl137 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part137 : Market.Rebate.Parts := eval% proposeParts ck137 cl137
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed137 : Market.Rebate.Checked pool (cache cl137) part137 := verifyParts _ _
theorem done137 : Dead ck137.N ck137.t ck137.O := stitch ck137 cl137 part137 nilClosed passed137
def ck138 : Key := ⟨6278,36,[6277, 103, 31, 3, 3, 127]⟩
def cl138 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part138 : Market.Rebate.Parts := eval% proposeParts ck138 cl138
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed138 : Market.Rebate.Checked pool (cache cl138) part138 := verifyParts _ _
theorem done138 : Dead ck138.N ck138.t ck138.O := stitch ck138 cl138 part138 nilClosed passed138
def ck139 : Key := ⟨28032,55,[28031, 103, 43, 31, 127, 24571]⟩
def cl139 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part139 : Market.Rebate.Parts := eval% proposeParts ck139 cl139
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed139 : Market.Rebate.Checked pool (cache cl139) part139 := verifyParts _ _
theorem done139 : Dead ck139.N ck139.t ck139.O := stitch ck139 cl139 part139 nilClosed passed139
def ck140 : Key := ⟨26162,49,[26161, 73, 43, 31, 3, 24571]⟩
def cl140 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part140 : Market.Rebate.Parts := eval% proposeParts ck140 cl140
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed140 : Market.Rebate.Checked pool (cache cl140) part140 := verifyParts _ _
theorem done140 : Dead ck140.N ck140.t ck140.O := stitch ck140 cl140 part140 nilClosed passed140
def ck141 : Key := ⟨25112,51,[25111, 103, 31, 3, 127, 24571]⟩
def cl141 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part141 : Market.Rebate.Parts := eval% proposeParts ck141 cl141
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed141 : Market.Rebate.Checked pool (cache cl141) part141 := verifyParts _ _
theorem done141 : Dead ck141.N ck141.t ck141.O := stitch ck141 cl141 part141 nilClosed passed141
def ck142 : Key := ⟨24572,48,[24571, 127, 3, 31, 43, 103, 73]⟩
def cl142 : List Key := [ck139,ck140,ck141]
set_option maxRecDepth 131072 in
noncomputable def part142 : Market.Rebate.Parts := eval% proposeParts ck142 cl142
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed142 : Market.Rebate.Checked pool (cache cl142) part142 := verifyParts _ _
theorem done142 : Dead ck142.N ck142.t ck142.O := stitch ck142 cl142 part142 (pushClosed done139 (pushClosed done140 (pushClosed done141 nilClosed))) passed142
def ck143 : Key := ⟨18542,47,[18541, 3, 31, 43, 103, 6143]⟩
def cl143 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part143 : Market.Rebate.Parts := eval% proposeParts ck143 cl143
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed143 : Market.Rebate.Checked pool (cache cl143) part143 := verifyParts _ _
theorem done143 : Dead ck143.N ck143.t ck143.O := stitch ck143 cl143 part143 nilClosed passed143
def ck144 : Key := ⟨6428672,100,[6428671, 131071, 6143, 31, 3, 127, 13183, 524287]⟩
def cl144 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part144 : Market.Rebate.Parts := eval% proposeParts ck144 cl144
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed144 : Market.Rebate.Checked pool (cache cl144) part144 := verifyParts _ _
theorem done144 : Dead ck144.N ck144.t ck144.O := stitch ck144 cl144 part144 nilClosed passed144
def ck145 : Key := ⟨524288,89,[524287, 13183, 127, 3, 31, 43, 73, 6143, 131071]⟩
def cl145 : List Key := [ck144]
set_option maxRecDepth 131072 in
noncomputable def part145 : Market.Rebate.Parts := eval% proposeParts ck145 cl145
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed145 : Market.Rebate.Checked pool (cache cl145) part145 := verifyParts _ _
theorem done145 : Dead ck145.N ck145.t ck145.O := stitch ck145 cl145 part145 (pushClosed done144 nilClosed) passed145
def ck146 : Key := ⟨13184,53,[13183, 127, 3, 31, 43, 73, 6143]⟩
def cl146 : List Key := [ck145]
set_option maxRecDepth 131072 in
noncomputable def part146 : Market.Rebate.Parts := eval% proposeParts ck146 cl146
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed146 : Market.Rebate.Checked pool (cache cl146) part146 := verifyParts _ _
theorem done146 : Dead ck146.N ck146.t ck146.O := stitch ck146 cl146 part146 (pushClosed done145 nilClosed) passed146
def ck147 : Key := ⟨11904,53,[11903, 127, 43, 103, 73, 6143]⟩
def cl147 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part147 : Market.Rebate.Parts := eval% proposeParts ck147 cl147
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed147 : Market.Rebate.Checked pool (cache cl147) part147 := verifyParts _ _
theorem done147 : Dead ck147.N ck147.t ck147.O := stitch ck147 cl147 part147 nilClosed passed147
def ck148 : Key := ⟨6144,46,[6143, 73, 103, 43, 31, 3, 127]⟩
def cl148 : List Key := [ck142,ck143,ck146,ck147]
set_option maxRecDepth 131072 in
noncomputable def part148 : Market.Rebate.Parts := eval% proposeParts ck148 cl148
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed148 : Market.Rebate.Checked pool (cache cl148) part148 := verifyParts _ _
theorem done148 : Dead ck148.N ck148.t ck148.O := stitch ck148 cl148 part148 (pushClosed done142 (pushClosed done143 (pushClosed done146 (pushClosed done147 nilClosed)))) passed148
def ck149 : Key := ⟨26162,43,[26161, 3, 3, 31, 73, 5503]⟩
def cl149 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part149 : Market.Rebate.Parts := eval% proposeParts ck149 cl149
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed149 : Market.Rebate.Checked pool (cache cl149) part149 := verifyParts _ _
theorem done149 : Dead ck149.N ck149.t ck149.O := stitch ck149 cl149 part149 nilClosed passed149
def ck150 : Key := ⟨18542,43,[18541, 3, 3, 31, 103, 5503]⟩
def cl150 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part150 : Market.Rebate.Parts := eval% proposeParts ck150 cl150
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed150 : Market.Rebate.Checked pool (cache cl150) part150 := verifyParts _ _
theorem done150 : Dead ck150.N ck150.t ck150.O := stitch ck150 cl150 part150 nilClosed passed150
def ck151 : Key := ⟨5504,42,[5503, 73, 103, 31, 3, 3, 127]⟩
def cl151 : List Key := [ck149,ck150]
set_option maxRecDepth 131072 in
noncomputable def part151 : Market.Rebate.Parts := eval% proposeParts ck151 cl151
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed151 : Market.Rebate.Checked pool (cache cl151) part151 := verifyParts _ _
theorem done151 : Dead ck151.N ck151.t ck151.O := stitch ck151 cl151 part151 (pushClosed done149 (pushClosed done150 nilClosed)) passed151
def ck152 : Key := ⟨4944,39,[4943, 73, 43, 31, 3, 127]⟩
def cl152 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part152 : Market.Rebate.Parts := eval% proposeParts ck152 cl152
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed152 : Market.Rebate.Checked pool (cache cl152) part152 := verifyParts _ _
theorem done152 : Dead ck152.N ck152.t ck152.O := stitch ck152 cl152 part152 nilClosed passed152
def ck153 : Key := ⟨128,35,[127, 3, 3, 31, 43, 103, 73]⟩
def cl153 : List Key := [ck136,ck137,ck138,ck148,ck151,ck152]
set_option maxRecDepth 131072 in
noncomputable def part153 : Market.Rebate.Parts := eval% proposeParts ck153 cl153
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed153 : Market.Rebate.Checked pool (cache cl153) part153 := verifyParts _ _
theorem done153 : Dead ck153.N ck153.t ck153.O := stitch ck153 cl153 part153 (pushClosed done136 (pushClosed done137 (pushClosed done138 (pushClosed done148 (pushClosed done151 (pushClosed done152 nilClosed)))))) passed153
def ck154 : Key := ⟨44,27,[3, 3, 31, 37, 43, 103]⟩
def cl154 : List Key := [ck4,ck5,ck8,ck13,ck153]
set_option maxRecDepth 131072 in
noncomputable def part154 : Market.Rebate.Parts := eval% proposeParts ck154 cl154
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed154 : Market.Rebate.Checked pool (cache cl154) part154 := verifyParts _ _
theorem done154 : Dead ck154.N ck154.t ck154.O := stitch ck154 cl154 part154 (pushClosed done4 (pushClosed done5 (pushClosed done8 (pushClosed done13 (pushClosed done153 nilClosed))))) passed154
theorem complete : Dead 44 27 [3, 3, 31, 37, 43, 103] := done154
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H3 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete Q
  have supply : ([3, 3, 31, 37, 43, 103] : List ℕ).prod = 45720567 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi
