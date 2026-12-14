import PureNumericDefault
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime

/-! Exact semantic tail of H3Prefix0366; session sess-20261214-0606-b3e8. -/

section
namespace WitegRejectedCover
open WitegForest
theorem registered_premise_of_rows (closed : RowsClosed) :
    ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      WitegMaskTables.kept w = false →
      ∃ e : ℕ, e ≤ 53 ∧
        ((searchMode w e .ordinary).unresolved = 0 ∨
         (searchMode w e .sixHoles).unresolved = 0) := by
  intro w lo _hi _prime residue rejected
  exact of_rows closed lo residue rejected
end WitegRejectedCover
end

section
namespace OrdinaryProduct
open Finset
def known : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
def spent : ℕ := 3*5*7*19
def labels : ℕ := 31*223*607
private theorem known_values : (∏ p ∈ known, (p + 1)) = 2^23 * spent ∧
    (∏ p ∈ known, p) = spent * labels := by decide +kernel
noncomputable def removePrime (p : ℕ) : ℕ →* ℕ where
  toFun n := ordCompl[p] n
  map_one' := by simp
  map_mul' a b := Nat.ordCompl_mul a b p
noncomputable def strip (w z : ℕ) : ℕ →* ℕ :=
  (removePrime z).comp ((removePrime w).comp (removePrime 2))
private theorem remove_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    removePrime p q = q := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q hp).mpr
  exact Or.inr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
private theorem remove_self {p : ℕ} (hp : p.Prime) : removePrime p p = 1 := by
  change ordCompl[p] p = 1
  simpa using (Nat.ordCompl_self_pow (k := 1) hp)
theorem conditions {w z : ℕ} (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2)
    (hz2 : z ≠ 2) (hzw : z ≠ w) :
    strip w z 2 = 1 ∧ strip w z w = 1 ∧ strip w z z = 1 ∧
    ∀ p, p.Prime → p ≠ 2 → p ≠ w → p ≠ z → strip w z p = p := by
  simp only [strip, MonoidHom.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [remove_self Nat.prime_two, map_one, map_one]
  · rw [remove_other Nat.prime_two hw hw2, remove_self hw, map_one]
  · rw [remove_other Nat.prime_two hz hz2, remove_other hw hz hzw, remove_self hz]
  · intro p hp hp2 hpw hpz
    rw [remove_other Nat.prime_two hp hp2, remove_other hw hp hpw, remove_other hz hp hpz]
theorem initial {P N : Finset ℕ} {e : ℕ → ℕ} {w z A a : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z)
    (repeated : ∀ p ∈ N, p = w ∨ p = z) (included : known ⊆ P)
    (balance : A * (∏ p ∈ P, (p+1)) = 2^a * (∏ p ∈ N, p^(e p)) * (∏ p ∈ P, p)) :
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let f := strip w z
  obtain ⟨two, first, second, other⟩ := conditions hw hz hw2 hz2 hzw
  have fix (p : ℕ) (hp : p ∈ P) : f p = p := by
    obtain ⟨pr, n2, nw, nz⟩ := ordinary p hp
    exact other p pr n2 nw nz
  have cleanSpent : f spent = spent := by
    have h3 := fix 3 (included (by decide)); have h5 := fix 5 (included (by decide))
    have h7 := fix 7 (included (by decide)); have h19 := fix 19 (included (by decide))
    simp only [spent, map_mul, h3, h5, h7, h19]
  have killed : (∏ p ∈ N, f (p ^ e p)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases repeated p hp with h | h
    · rw [h, map_pow, show f w = 1 from first, one_pow]
    · rw [h, map_pow, show f z = 1 from second, one_pow]
  have killed_powers : (∏ p ∈ N, (f p) ^ e p) = 1 := by
    simpa only [map_pow] using killed
  have fixed_prod : (∏ p ∈ P, f p) = ∏ p ∈ P, p := Finset.prod_congr rfl fix
  have all : (∏ p ∈ P, (p+1)) ∣ 2^a * (∏ p ∈ N, p^e p) * (∏ p ∈ P, p) := by
    rw [← balance]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := all
  have mapped := congrArg f hq
  simp only [map_mul, map_pow, map_prod, show f 2 = 1 from two, one_pow,
    one_mul, killed_powers, fixed_prod] at mapped
  have splitId := Finset.prod_sdiff included (f := fun p : ℕ => p)
  have re : (∏ p ∈ known, f (p+1)) = spent := by
    rw [← map_prod, known_values.1, map_mul, map_pow, show f 2 = 1 from two, one_pow, one_mul, cleanSpent]
  have mappedSplit := Finset.prod_sdiff included (f := fun p : ℕ => f (p+1))
  rw [← splitId, known_values.2, ← mappedSplit, re] at mapped
  refine ⟨f q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < spent by decide)
  calc
    spent * (labels * (∏ p ∈ P \ known,p)) = (∏ p ∈ P \ known,p) * (spent * labels) := by ac_rfl
    _ = ((∏ p ∈ P \ known, f (p+1)) * spent) * f q := mapped
    _ = spent * ((∏ p ∈ P \ known, f (p+1)) * f q) := by ac_rfl
end OrdinaryProduct
end

section
namespace OrdinaryProduct
open Finset
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (v : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have simple (p : ℕ) (mp : p ∈ n.primeFactors) (n2 : p ≠ 2) (nk : p ∉ K) :
      n.factorization p = 1 := by
    have out : p ≠ z ∧ p ≠ w := by simpa [K] using nk
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mp)
      n2 (Nat.dvd_of_mem_primeFactors mp) out.1 out.2
  have eqn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  have ordinary (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z := by
    obtain ⟨hp',out⟩ := Finset.mem_filter.mp hp
    have ne : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'), Finset.ne_of_mem_erase hp', ne.2, ne.1⟩
  have members (p : ℕ) (hp : p ∈ N) : p = w ∨ p = z := by
    simpa [K,or_comm] using (Finset.mem_filter.mp hp).2
  have incl : known ⊆ P := by
    intro p hp
    have vals : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 := by simpa [known] using hp
    have small : p ≤ 607 := by omega
    have nottwo : p ≠ 2 := by omega
    have isprime : p.Prime := by
      rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    have hdvd := forced p (by simpa using vals)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨nottwo,Nat.mem_primeFactors.mpr ⟨isprime,hdvd,unit.2.ne'⟩⟩,
      by simp [K]; omega⟩
  exact initial (e := n.factorization) hw hz hw2 hz2 (by omega) ordinary members incl eqn
end OrdinaryProduct
end

section
namespace WitegTerminalCoverage
abbrev Exponents := ℕ × ℕ × ℕ
def exponents (w z p : ℕ) : Exponents :=
  ((p+1).factorization 2, (p+1).factorization w, (p+1).factorization z)
def value (w z : ℕ) (x : Exponents) : ℕ := 2^x.1 * w^x.2.1 * z^x.2.2
def terminal (w z p : ℕ) : Prop := (p+1).primeFactors ⊆ {2,w,z}
theorem reconstruct {w z p : ℕ} (hw : 2 < w) (hz : w < z) (hp : terminal w z p) :
    p+1 = value w z (exponents w z p) := by
  have h₂w : (2 : ℕ) ≠ w := by omega
  have h₂z : (2 : ℕ) ≠ z := by omega
  have hwz : w ≠ z := by omega
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q ^ (p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)
    _ = ∏ q ∈ ({2,w,z} : Finset ℕ), q ^ (p+1).factorization q := by
      apply Finset.prod_subset hp
      intro q _ hq
      have hzero : (p+1).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hq
      simp [hzero]
    _ = _ := by simp [value, exponents, h₂w, h₂z, hwz, mul_assoc]
theorem index_injOn {w z : ℕ} (hw : 2 < w) (hz : w < z) :
    Set.InjOn (exponents w z) {p | terminal w z p} := by
  intro p hp q hq h
  have hsum := (reconstruct hw hz hp).trans ((congrArg (value w z) h).trans
    (reconstruct hw hz hq).symm)
  exact Nat.succ.inj hsum
theorem positive_binary_index {w z p : ℕ} (h : 2 ∣ p+1) :
    0 < (exponents w z p).1 :=
  Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h
def enumerated (w K I : ℕ) (possible : ℕ → Bool) : Finset ℕ :=
  (((Finset.range K).product (Finset.range (I+1))).image
    (fun x : ℕ × ℕ => 2^(x.1+1) * w^x.2 - 1)).filter (fun p => possible p = true)
def omitted (K I : ℕ) (x : Exponents) : Prop :=
  0 < x.2.2 ∨ (x.2.2 = 0 ∧ I < x.2.1) ∨
    (x.2.2 = 0 ∧ x.2.1 ≤ I ∧ K < x.1)
theorem enumerated_or_omitted {w z p K I : ℕ} {possible : ℕ → Bool}
    (hw : 2 < w) (hz : w < z) (hp : terminal w z p)
    (evenSucc : 2 ∣ p+1) (accepted : possible p = true) :
    p ∈ enumerated w K I possible ∨ omitted K I (exponents w z p) := by
  let x := exponents w z p
  have hpositive : 0 < x.1 := positive_binary_index (w := w) (z := z) evenSucc
  have hrec : p+1 = value w z x := reconstruct hw hz hp
  by_cases hj : 0 < x.2.2
  · exact Or.inr (Or.inl hj)
  have hj0 : x.2.2 = 0 := by omega
  by_cases hi : I < x.2.1
  · exact Or.inr (Or.inr (Or.inl ⟨hj0, hi⟩))
  have hi' : x.2.1 ≤ I := by omega
  by_cases hk : K < x.1
  · exact Or.inr (Or.inr (Or.inr ⟨hj0, hi', hk⟩))
  left
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(x.1-1,x.2.1), ?_, ?_⟩, accepted⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · change 2 ^ (x.1 - 1 + 1) * w ^ x.2.1 - 1 = p
    have hx : x.1 - 1 + 1 = x.1 := by omega
    rw [hx]
    simp only [value, hj0, pow_zero, mul_one] at hrec
    omega
theorem sum_le_index_cover {w z : ℕ} (hw : 2 < w) (hz : w < z)
    (donors : Finset ℕ) (cover : Finset Exponents)
    (supported : ∀ p ∈ donors, terminal w z p)
    (covered : ∀ p ∈ donors, exponents w z p ∈ cover)
    {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (weight : Exponents → M) (nonneg : ∀ x ∈ cover, 0 ≤ weight x) :
    ∑ p ∈ donors, weight (exponents w z p) ≤ ∑ x ∈ cover, weight x := by
  calc
    _ = ∑ x ∈ donors.image (exponents w z), weight x := by
      apply Eq.symm
      apply Finset.sum_image
      intro p hp q hq hpq
      exact index_injOn hw hz (supported p hp) (supported q hq) hpq
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact covered p hp
      · exact fun x hx _ => nonneg x hx
end WitegTerminalCoverage
end

section
namespace WitegStripSupport
noncomputable abbrev residual (w z n : ℕ) := ordCompl[z] (ordCompl[w] (ordCompl[2] n))
private theorem outside_dvd {q n w z : ℕ} (prime : q.Prime) (hw : w.Prime) (hz : z.Prime)
    (q2 : q ≠ 2) (qw : q ≠ w) (qz : q ≠ z) (dv : q ∣ n) :
    q ∣ residual w z n := by
  have avoids {r : ℕ} (pr : r.Prime) (ne : q ≠ r) : ¬r ∣ q :=
    fun h => ne ((Nat.prime_dvd_prime_iff_eq pr prime).mp h).symm
  exact Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd dv
      (avoids Nat.prime_two q2)) (avoids hw qw)) (avoids hz qz)
theorem residual_one_iff {n w z : ℕ} (hn : n ≠ 0) (hw : w.Prime) (hz : z.Prime) :
    residual w z n = 1 ↔ n.primeFactors ⊆ ({2,w,z} : Finset ℕ) := by
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have ha : a ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hb : b ≠ 0 := (Nat.ordCompl_pos w ha).ne'
  have intoB : residual w z n ∣ b := Nat.ordCompl_dvd b z
  have intoA : b ∣ a := Nat.ordCompl_dvd a w
  have intoN : a ∣ n := Nat.ordCompl_dvd n 2
  constructor
  · intro one q hq
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have div := outside_dvd (Nat.prime_of_mem_primeFactors hq) hw hz h.1 h.2.1 h.2.2
      (Nat.dvd_of_mem_primeFactors hq)
    rw [one] at div
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.eq_one_of_dvd_one div)
  · intro supported
    by_contra notOne
    let q := (residual w z n).minFac
    have prime : q.Prime := Nat.minFac_prime notOne
    have dq : q ∣ residual w z n := Nat.minFac_dvd _
    have cb := dvd_trans dq intoB
    have ca := dvd_trans cb intoA
    have member := supported (Nat.mem_primeFactors.mpr ⟨prime, dvd_trans ca intoN, hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with eq | eq | eq
    · exact Nat.not_dvd_ordCompl Nat.prime_two hn ((congrArg (fun t => t ∣ a) eq).mp ca)
    · exact Nat.not_dvd_ordCompl hw ha ((congrArg (fun t => t ∣ b) eq).mp cb)
    · exact Nat.not_dvd_ordCompl hz hb ((congrArg (fun t => t ∣ residual w z n) eq).mp dq)
theorem split_successor {p w z : ℕ} (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (evenSucc : 2 ∣ p+1) :
    let n := p+1
    let k := n.factorization 2
    let i := n.factorization w
    let j := n.factorization z
    0 < k ∧ (w^i * (z^j * residual w z n)) % 2 = 1 ∧
      n = 2^k * (w^i * (z^j * residual w z n)) := by
  dsimp only
  let n := p+1
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have hn : n ≠ 0 := Nat.succ_ne_zero p
  have f2 : n = 2^n.factorization 2 * a := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have fw : a = w^n.factorization w * b := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self a w).symm
    have same : a.factorization w = n.factorization w := by
      change (ordCompl[2] n).factorization w = _
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hw2]
    exact e.trans (congrArg (fun t => w^t * b) same)
  have fz : b = z^n.factorization z * residual w z n := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self b z).symm
    have same : b.factorization z = n.factorization z := by
      change (ordCompl[w] (ordCompl[2] n)).factorization z = _
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne hzw,Nat.factorization_ordCompl,Finsupp.erase_ne hz2]
    exact e.trans (congrArg (fun t => z^t * residual w z n) same)
  have tail := fw.trans (congrArg (fun t => w^n.factorization w * t) fz)
  have odd : a % 2 = 1 := by
    have h : a % 2 ≠ 0 := fun zero => (Nat.not_dvd_ordCompl Nat.prime_two hn) (Nat.dvd_of_mod_eq_zero zero)
    omega
  exact ⟨Nat.prime_two.factorization_pos_of_dvd hn evenSucc, (congrArg (· % 2) tail).symm.trans odd,
    f2.trans (congrArg (fun t => 2^n.factorization 2 * t) tail)⟩
end WitegStripSupport
end

section
namespace WitegOrdinaryCapacity
open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor
open scoped Classical
theorem stripped_iff_terminal {w z p : ℕ} (hw : w.Prime) (hz : z.Prime) :
    OrdinaryProduct.strip w z (p+1) = 1 ↔ WitegTerminalCoverage.terminal w z p := by
  change WitegStripSupport.residual w z (p+1) = 1 ↔ (p+1).primeFactors ⊆ {2,w,z}
  exact WitegStripSupport.residual_one_iff (Nat.succ_ne_zero p) hw hz
theorem ordinary_abundance {tags pending : List ℕ} {L Z w z : ℕ} {permit : ℕ → Bool}
    (hL : 2 ≤ L) (evenL : L % 2 = 0)
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (zFloor : min L Z ≤ z)
    (poolDistinct : (tags ++ pending).Nodup)
    (prime : ∀ q ∈ tags ++ pending, q.Prime)
    (ledger : (pending.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧ 2 ∣ p+1) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) tags *
      product (fun p => if WitegTerminalCoverage.terminal w z p then cap (max 2 p) else 1) pending := by
  have ready (p : ℕ) (hp : p ∈ pending) :
      L ≤ p ∧ permit p = true ∧ ∃ k i j : ℕ, 0 < k ∧
        (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) ∧
        (0 < j → min L Z ≤ z) := by
    obtain ⟨lo,permitted,even⟩ := ground p hp
    obtain ⟨positive,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    refine ⟨lo,permitted,(p+1).factorization 2,(p+1).factorization w,(p+1).factorization z,
      positive,?_,?_,fun _ => zFloor⟩
    · exact odd
    · exact form
  have bound := WitegAllocatedMass.residual_abundance (fun p => OrdinaryProduct.strip w z (p+1))
    hL evenL hw.two_le poolDistinct (fun q h => (prime q h).two_le)
    (fun q h d => (Nat.dvd_prime (prime q h)).mp) ledger ready
  simpa only [stripped_iff_terminal hw hz] using bound
end WitegOrdinaryCapacity
end

section
namespace WitegDonorFilter
private theorem reduced_square_mul (x b m : Nat) :
    ((x % m)^2 * b) % m = (x^2 * b) % m := by
  calc
    _ = (((x % m)^2) % m * (b % m)) % m := Nat.mul_mod _ _ _
    _ = ((x^2 % m) * (b % m)) % m := by rw [← Nat.pow_mod x 2 m]
    _ = _ := (Nat.mul_mod _ _ _).symm
theorem powStep_spec (fuel a m e : Nat) (enough : e < 2^fuel) :
    powStep a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have ez : e = 0 := by simpa using enough
    simp [ez, powStep]
  | succ fuel ih =>
    have half : e/2 < 2^fuel := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using enough)
    have decomp : (a^(e/2))^2 * a^(e%2) = a^e := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [powStep, ih _ half, reduced_square_mul, decomp]
theorem powMod_spec (a e m : Nat) : powMod a e m = a^e % m := by
  apply powStep_spec
  by_cases h : e = 0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
theorem permitted_of_tests {w p : Nat} (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1)
    (fermat : ∀ a ∈ [2,3,5,7,11], a^(p-1) % p = 1) :
    permitted w p = true := by
  simp only [permitted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨⟨large,ne⟩,?_⟩,?_⟩
  · intro q hq hzero
    exact saturated q hq (Nat.dvd_of_mod_eq_zero hzero)
  · intro a ha
    rw [powMod_spec,fermat a ha]
private theorem odd_power_mod_three (j : Nat) : 2 ^ (2*j+1) % 3 = 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih]
theorem terminal_even_exponent {p z k : Nat} (hp : 3 < p)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (hz : z % 3 = 2)
    (terminal : p+1 = 2^k*z) : k % 2 = 0 := by
  by_cases even : k % 2 = 0
  · exact even
  · have odd : k = 2 * (k/2) + 1 := by omega
    have residue : 2^k % 3 = 2 :=
      (congrArg (fun n : Nat => 2^n % 3) odd).trans (odd_power_mod_three _)
    have h := congrArg (· % 3) terminal
    change (p+1)%3 = (2^k*z)%3 at h
    rw [Nat.mul_mod, residue, hz] at h
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega
theorem large_z_donor {p z : Nat} (hp : 3 < p) (hz : z % 3 = 2)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) (supplies : 2*z ∣ p+1) :
    4*z ≤ p+1 := by
  obtain ⟨m, hm⟩ := supplies
  have hne : m ≠ 1 := by
    intro one
    rw [one, Nat.mul_one] at hm
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain h | h := prime 3 hdiv <;> omega
  have mpos : m ≠ 0 := by intro zero; simp [zero] at hm
  have lower := Nat.mul_le_mul_left (2*z) (show 2 ≤ m by omega)
  calc
    4*z = 2*z*2 := by omega
    _ ≤ 2*z*m := lower
    _ = p+1 := hm.symm
end WitegDonorFilter
end

section
namespace WitegPrimeFilter
theorem permitted_prime {w p : ℕ} (hp : p.Prime) (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1) :
    WitegDonorFilter.permitted w p = true := by
  apply WitegDonorFilter.permitted_of_tests large ne saturated
  intro a ha
  have bounds : a ≠ 0 ∧ a ≤ 11 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  have cop := (Nat.coprime_of_lt_prime bounds.1 (by omega : a < p) hp).symm
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp cop
  change a^(p-1) % p = 1 % p at h
  simpa only [Nat.mod_eq_of_lt (by omega : 1 < p)] using h
end WitegPrimeFilter
end

section
namespace WitegSaturatedLedger
private theorem small_coprime_product {r L : Nat} {resources : List Nat}
    (pos : 0 < r) (small : r < L) (large : ∀ q ∈ resources, L ≤ q)
    (prime : ∀ q ∈ resources, ∀ d, d ∣ q → d = 1 ∨ d = q) :
    Nat.Coprime r resources.prod := by
  have h := WitegFiniteAbundance.costs_coprime_vertices (costs := [r])
    (L := L) (vertices := resources) (by simpa using And.intro pos small) large prime
  simpa using h
private theorem mem_dvd_prod {xs : List Nat} {d : Nat} (hd : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with e | hx
    · subst x
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hx) (Nat.dvd_mul_left _ _)
theorem no_small_divisor {w z r : Nat} {tags pending : List Nat} {d : Nat → Nat}
    (rlo : 1 < r) (rhi : r < 31) (odd : Nat.Coprime r 2)
    (bases : ∀ q ∈ [w,z], 31 ≤ q)
    (basePrime : ∀ q ∈ [w,z], ∀ a, a ∣ q → a = 1 ∨ a = q)
    (large : ∀ q ∈ tags ++ pending, 31 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ a, a ∣ q → a = 1 ∨ a = q)
    (ledger : (pending.map d).prod ∣ tags.prod * pending.prod)
    {p k i j : Nat} (hp : p ∈ pending)
    (form : p+1 = (2^k * w^i * z^j) * d p) : ¬r ∣ p+1 := by
  have oneBase (q : Nat) (hq : q ∈ [w,z]) : Nat.Coprime r q := by
    have hc := small_coprime_product (resources := [q]) (L := 31)
      (show 0 < r by omega) rhi (by simpa using bases q hq) (by simpa using basePrime q hq)
    simpa using hc
  have cof : Nat.Coprime r (2^k * w^i * z^j) :=
    ((odd.pow_right k).mul_right ((oneBase w (by simp)).pow_right i)).mul_right
      ((oneBase z (by simp)).pow_right j)
  have resource := small_coprime_product (show 0 < r by omega) rhi large prime
  rw [List.prod_append] at resource
  intro divides
  rw [form] at divides
  have cost := cof.dvd_of_dvd_mul_left divides
  have used := mem_dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩ : d p ∈ pending.map d)
  have paid := Nat.dvd_trans (Nat.dvd_trans cost used) ledger
  have one := Nat.dvd_gcd (Nat.dvd_refl r) paid
  rw [show Nat.gcd r (tags.prod * pending.prod) = 1 from resource] at one
  have := Nat.eq_one_of_dvd_one one
  omega
end WitegSaturatedLedger
end

section
namespace WitegRegisteredStart
open Finset
def tags : List ℕ := [31,223,607]
noncomputable def remaining (n w z : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ)) \ OrdinaryProduct.known
noncomputable def pending (n w z : ℕ) : List ℕ := (remaining n w z).sort
private theorem tag_facts {q : ℕ} (h : q ∈ tags) : q.Prime ∧ 31 ≤ q ∧ q ≤ 607 := by
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide, by decide⟩
private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm
theorem initial_state {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let Q := pending n w z
    Q.SortedLT ∧ (tags ++ Q).Nodup ∧
    (∀ q ∈ tags ++ Q, q.Prime ∧ 31 ≤ q) ∧
    (Q.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * Q.prod ∧
    ∀ p ∈ Q, 2100 ≤ p ∧ 2 ∣ p+1 ∧ p ≠ w ∧ p ≠ z ∧
      WitegDonorFilter.permitted w p = true := by
  let Q := pending n w z
  let d (p : ℕ) := OrdinaryProduct.strip w z (p+1)
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  have actual {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ 2100 ≤ p ∧ p ≠ w ∧ p ≠ z ∧ 2 ∣ p+1 := by
    have mem : p ∈ remaining n w z := (Finset.mem_sort (· ≤ ·)).mp hp
    obtain ⟨inside, fresh⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨erased,other⟩ := Finset.mem_filter.mp inside
    have member := Finset.mem_of_mem_erase erased
    have prime := Nat.prime_of_mem_primeFactors member
    have ne2 := Finset.ne_of_mem_erase erased
    have excluded : p ≠ z ∧ p ≠ w := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using other
    have lower : 2100 ≤ p := by
      by_contra h
      obtain is2 | hsmall := small p prime (Nat.dvd_of_mem_primeFactors member) (by omega)
      · exact ne2 is2
      · exact fresh (by simpa only [OrdinaryProduct.known,Finset.mem_insert,Finset.mem_singleton] using hsmall)
    obtain ⟨b,odd⟩ := prime.odd_of_ne_two ne2
    exact ⟨prime,lower,excluded.2,excluded.1,⟨b+1, by omega⟩⟩
  have pool (p : ℕ) (hp : p ∈ tags ++ Q) : p.Prime ∧ 31 ≤ p := by
    rcases List.mem_append.mp hp with ht|hq
    · exact ⟨(tag_facts ht).1,(tag_facts ht).2.1⟩
    · exact ⟨(actual hq).1, (by decide : 31 ≤ 2100).trans (actual hq).2.1⟩
  have distinct : (tags ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨by decide, (remaining n w z).sort_nodup (· ≤ ·), ?_⟩
    intro p hp q hq
    have := (tag_facts hp).2.2
    have := (actual hq).2.1
    omega
  have ledger : (Q.map d).prod ∣ tags.prod * Q.prod := by
    have reg := OrdinaryProduct.from_registered unit rep wlo whi zlo forced binary
    have own : (Q.map d).prod = ∏ p ∈ remaining n w z, d p := sorted_product _ _
    have primes : Q.prod = ∏ p ∈ remaining n w z, p := by
      simpa only [Q,pending,List.map_id_fun,id_eq] using sorted_product (remaining n w z) id
    rw [own,primes]
    exact reg
  refine ⟨(remaining n w z).sortedLT_sort,distinct,pool,ledger,?_⟩
  intro p hp
  obtain ⟨hprime,lower,pw,pz,even⟩ := actual hp
  refine ⟨lower,even,pw,pz,WitegPrimeFilter.permitted_prime hprime lower pw ?_⟩
  intro r hr
  have rvals : r=3 ∨ r=5 ∨ r=7 ∨ r=19 := by simpa using hr
  have rb : 1 < r ∧ r < 31 ∧ Nat.Coprime r 2 := by
    rcases rvals with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨_,_,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
  refine WitegSaturatedLedger.no_small_divisor rb.1 rb.2.1 rb.2.2
    (w := w) (z := z) (tags := tags) (pending := Q) (d := d)
    (k := (p+1).factorization 2) (i := (p+1).factorization w) (j := (p+1).factorization z)
    ?_ ?_ ?_ ?_ ledger hp ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> omega
  · intro q hq t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact (Nat.dvd_prime hw).mp
    · exact (Nat.dvd_prime hz).mp
  · exact fun q hq => (pool q hq).2
  · exact fun q hq t => (Nat.dvd_prime (pool q hq).1).mp
  · have hd : d p = WitegStripSupport.residual w z (p+1) := rfl
    rw [hd]
    simpa only [Nat.mul_assoc] using form
end WitegRegisteredStart
end

section
namespace WitegBalance
open WitegForest
abbrev forced : List Nat := [3,5,7,19,31,223,607]
theorem initial_of_unitary_kernel {pending : List Nat} {u v w : Nat}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (pos : ∀ p ∈ pending, 0 < p)
    (kernel : ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod)
      = (2*(u*v*w))*(pending.prod*forced.prod)) :
    Balanced Fraction.one pending ((u+1)*(v+1)*(w+1)) (u*v*w) 4196191 4194304 := by
  apply initial (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
    (Nat.mul_pos (Nat.mul_pos hu hv) hw) (by decide) pos
  let g := 2*3*5*7*19
  have up : (forced.map Nat.succ).prod = g*4194304 := by decide
  have down : 2*forced.prod = g*4196191 := by decide
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g by decide)
  calc
    _ = ((u+1)*(v+1)*(w+1)) * ((pending.map Nat.succ).prod*(forced.map Nat.succ).prod) := by
      change g * ((pending.map Nat.succ).prod * ((u+1)*(v+1)*(w+1)) * 4194304) = _
      rw [up]; ac_rfl
    _ = (2*(u*v*w))*(pending.prod*forced.prod) := kernel
    _ = (u*v*w)*pending.prod*(2*forced.prod) := by ac_rfl
    _ = _ := by rw [down]; ac_rfl
end WitegBalance
end

section
namespace WitegRegisteredBalance
open Finset WitegBalance WitegForest
private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forcedDiv : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (binary : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    let Q := (P \ OrdinaryProduct.known).sort
    let u := 2 ^ n.factorization 2
    let v := w ^ n.factorization w
    let t := z ^ n.factorization z
    Balanced Fraction.one Q ((u+1)*(v+1)*(t+1)) (u*v*t) 4196191 4194304 := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  let Q := (P \ OrdinaryProduct.known).sort
  let u := 2 ^ n.factorization 2
  let v := w ^ n.factorization w
  let t := z ^ n.factorization z
  have hzw : z ≠ w := by omega
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  have simple (p : ℕ) (mem : p ∈ n.primeFactors) (ne2 : p ≠ 2) (out : p ∉ K) :
      n.factorization p = 1 := by
    have apart : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mem)
      ne2 (Nat.dvd_of_mem_primeFactors mem) apart.1 apart.2
  have same : N = K := by
    ext p
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro pk
      obtain ⟨prime,p2,square⟩ := (hS p).mp pk
      have dv : p ∣ n := dvd_trans (show p ∣ p^2 by rw [pow_two]; exact Nat.dvd_mul_right _ _) square
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨p2,Nat.mem_primeFactors.mpr ⟨prime,dv,unit.2.ne'⟩⟩,pk⟩
  have includes : OrdinaryProduct.known ⊆ P := by
    intro q hq
    have vals : q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 := by
      simpa [OrdinaryProduct.known] using hq
    have limit : q ≤ 607 := by omega
    have prime : q.Prime := by
      rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    have dvd := forcedDiv q (by simpa using vals)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by omega,Nat.mem_primeFactors.mpr ⟨prime,dvd,unit.2.ne'⟩⟩,by simp [K]; omega⟩
  have pos (q : ℕ) (hq : q ∈ Q) : 0 < q := by
    have before := (Finset.mem_sort (· ≤ ·)).mp hq
    have ordinary := (Finset.mem_sdiff.mp before).1
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ordinary).1)).pos
  have np : (∏ p ∈ P, (p+1)) = (Q.map Nat.succ).prod*(forced.map Nat.succ).prod := by
    have first : (Q.map Nat.succ).prod = ∏ p ∈ P \ OrdinaryProduct.known, (p+1) := by
      simpa only [Nat.succ_eq_add_one] using
        sorted_product (P \ OrdinaryProduct.known) Nat.succ
    have second : (forced.map Nat.succ).prod = ∏ p ∈ OrdinaryProduct.known, (p+1) := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have dp : (∏ p ∈ P, p) = Q.prod*forced.prod := by
    have first : Q.prod = ∏ p ∈ P \ OrdinaryProduct.known, p := by
      simpa only [List.map_id_fun,id_eq] using sorted_product (P \ OrdinaryProduct.known) id
    have second : forced.prod = ∏ p ∈ OrdinaryProduct.known, p := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have nn : (∏ q ∈ N, (1+q^n.factorization q)) = (v+1)*(t+1) := by
    rw [same]
    simp [K,v,t,hzw,Nat.add_comm,Nat.mul_comm]
  have nd : (∏ q ∈ N, q^n.factorization q) = v*t := by
    rw [same]
    simp [K,v,t,hzw,Nat.mul_comm]
  have equation := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  change (u+1)*(∏ q ∈ N,(1+q^n.factorization q))*(∏ p ∈ P,(p+1)) =
    2^(n.factorization 2+1)*(∏ q ∈ N,q^n.factorization q)*(∏ p ∈ P,p) at equation
  apply initial_of_unitary_kernel (pow_pos (by decide : 0 < (2 : ℕ)) _)
    (pow_pos (by omega : 0 < w) _) (pow_pos (by omega : 0 < z) _) pos
  simpa only [nn,nd,np,dp,Nat.pow_succ,u,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using equation
end WitegRegisteredBalance
end

section
namespace WitegChoiceCoverage
theorem select_sublist {α : Type} [DecidableEq α] {actual candidates : List α}
    (distinct : actual.Nodup) (covered : actual ⊆ candidates) :
    ∃ selected : List α, selected.Sublist candidates ∧ selected.Perm actual := by
  induction candidates generalizing actual with
  | nil =>
    cases actual with
    | nil => exact ⟨[], .slnil, .nil⟩
    | cons x xs => exact False.elim (List.not_mem_nil (covered (show x ∈ x :: xs by simp)))
  | cons x xs ih =>
    by_cases found : x ∈ actual
    · have rest : actual.erase x ⊆ xs := by
        intro y hy
        obtain ⟨hne, member⟩ := distinct.mem_erase_iff.mp hy
        exact (List.mem_cons.mp (covered member)).resolve_left hne
      obtain ⟨selected, sub, perm⟩ := ih (distinct.erase x) rest
      exact ⟨x :: selected, .cons_cons x sub, (perm.cons x).trans (List.perm_cons_erase found).symm⟩
    · have rest : actual ⊆ xs := by
        intro y hy
        exact (List.mem_cons.mp (covered hy)).resolve_left (fun h => found (h ▸ hy))
      obtain ⟨selected, sub, perm⟩ := ih distinct rest
      exact ⟨selected, .cons x sub, perm⟩
private theorem perm_prod {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem child_exists {pool L remainingCost : Nat} {candidates actual : List (Nat × Nat)}
    {later : List Nat} (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (actual.map Prod.snd).prod * remainingCost ∣
      pool * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ selected ∈ WitegFiniteAbundance.admissibleChoices pool candidates,
      selected.Perm actual ∧ remainingCost ∣
        ((pool / (selected.map Prod.snd).prod) * (selected.map Prod.fst).prod) * later.prod := by
  obtain ⟨selected, sub, perm⟩ := select_sublist distinct covered
  have sameCosts := perm.map Prod.snd
  have samePrimes := (perm.map Prod.fst).append_right later
  have choice := WitegFiniteAbundance.selection_preserves_ledger sub
    (fun d hd => small d (sameCosts.mem_iff.mp hd))
    (fun q hq => large q (samePrimes.mem_iff.mp hq))
    (fun q hq => prime q (samePrimes.mem_iff.mp hq))
    (by simpa only [perm_prod sameCosts, perm_prod (perm.map Prod.fst)] using ledger)
  exact ⟨selected, choice.1, perm, choice.2⟩
end WitegChoiceCoverage
end

section
namespace WitegChildState
abbrev kept (tags : List Nat) (chosen : List (Nat × Nat)) : Nat × List Nat :=
  WitegTagConsume.consume tags (tags.prod / (chosen.map Prod.snd).prod)
def nextTags (tags : List Nat) (chosen : List (Nat × Nat)) : List Nat :=
  (chosen.map Prod.fst ++ (kept tags chosen).2).mergeSort
private theorem prod_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem represents_slab {tags later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining : Nat}
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ d, d ∣ q → d=1 ∨ d=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ d ∈ actual.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ d, d ∣ q → d=1 ∨ d=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      ∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags := by
  obtain ⟨chosen, choice, perm, inv⟩ :=
    WitegChoiceCoverage.child_exists distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp choice).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  obtain ⟨one, prod, sub⟩ := WitegTagConsume.consume_exact tagpos tagprime divides
  change (kept tags chosen).1 = 1 at one
  change (kept tags chosen).2.prod = _ at prod
  change (kept tags chosen).2.reverse.Sublist tags at sub
  refine ⟨chosen, choice, perm, one, ?_, ?_⟩
  · have sorted := prod_perm (List.mergeSort_perm (chosen.map Prod.fst ++ (kept tags chosen).2) (fun a b => decide (a ≤ b)))
    unfold nextTags
    rw [sorted, List.prod_append, prod, Nat.mul_comm (chosen.map Prod.fst).prod]
    exact inv
  · intro q hq
    rw [nextTags, List.mem_mergeSort, List.mem_append] at hq
    rcases hq with fresh | old
    · exact Or.inl ((perm.map Prod.fst).mem_iff.mp fresh)
    · exact Or.inr (sub.subset (by simpa using old))
end WitegChildState
end

section
namespace WitegBalancedChild
open WitegForest WitegBalance WitegChildState
private theorem next_distinct {tags pending later : List Nat} {chosen actual : List (Nat × Nat)}
    (pool : (tags ++ pending).Nodup) (slab : pending.Perm (actual.map Prod.fst ++ later))
    (choice : chosen.Perm actual) (retained : (kept tags chosen).2.reverse.Sublist tags) :
    (nextTags tags chosen ++ later).Nodup := by
  let ps := chosen.map Prod.fst
  let ks := (kept tags chosen).2
  have split : pending.Perm (ps ++ later) := slab.trans ((choice.map Prod.fst).symm.append_right later)
  have source := (split.append_left tags).nodup pool
  have small : (ks.reverse ++ (ps ++ later)).Nodup := (retained.append_right _).nodup source
  have forward := ((List.reverse_perm ks).append_right (ps ++ later)).nodup small
  have flipped := (List.perm_append_comm_assoc ks ps later).nodup forward
  have unsorted : ((ps ++ ks) ++ later).Nodup := by
    simpa only [List.append_assoc] using flipped
  exact ((List.mergeSort_perm (ps ++ ks) (fun x y => decide (x ≤ y))).symm.append_right later).nodup unsorted
private theorem next_sorted (tags : List Nat) (chosen : List (Nat × Nat)) :
    (nextTags tags chosen).Pairwise (· ≤ ·) := by
  have trans (a b c : Nat) (ab : decide (a ≤ b) = true) (bc : decide (b ≤ c) = true) :
      decide (a ≤ c) = true := decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a b
  simpa only [nextTags, decide_eq_true_eq] using
    List.pairwise_mergeSort trans total (chosen.map Prod.fst ++ (kept tags chosen).2)
theorem exists_child {tags pending later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining m d a b : Nat} {r : Fraction}
    (parent : Balanced r pending m d a b) (pool : (tags ++ pending).Nodup)
    (slab : pending.Perm (actual.map Prod.fst ++ later))
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ t ∈ actual.map Prod.snd, 0 < t ∧ t < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  obtain ⟨chosen,hchosen,hperm,one,paid,origin⟩ :=
    represents_slab tagpos tagprime distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp hchosen).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  have retained := (WitegTagConsume.consume_exact tagpos tagprime divides).2.2
  exact ⟨chosen,hchosen,hperm,one,paid,next_sorted tags chosen,
    next_distinct pool slab hperm retained,origin,advance parent slab hperm⟩
end WitegBalancedChild
end

section
namespace WitegSlabPartition
open WitegBalance WitegForest WitegChildState
def slab (L : Nat) (pending : List Nat) := pending.filter (fun p => decide (p < 2*L))
def future (L : Nat) (pending : List Nat) := pending.filter (fun p => !decide (p < 2*L))
def pairs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :=
  (slab L pending).map (fun p => (p,cost p))
private theorem ids (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.fst = slab L pending := by
  simp only [pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq]
private theorem costs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.snd = (slab L pending).map cost := by
  simp only [pairs,List.map_map,Function.comp_def]
private theorem split (L : Nat) (pending : List Nat) :
    pending.Perm (slab L pending ++ future L pending) := (List.filter_append_perm _ _).symm
private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh
theorem partition_ledger (cost : Nat → Nat) (L : Nat) {tags pending : List Nat}
    (parent : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ((pairs cost L pending).map Prod.snd).prod * ((future L pending).map cost).prod ∣
      tags.prod * (((pairs cost L pending).map Prod.fst).prod * (future L pending).prod) := by
  have perm := split L pending
  rw [prod_perm (perm.map cost),List.map_append,List.prod_append,prod_perm perm,List.prod_append] at parent
  simpa only [ids,costs] using parent
theorem cost_lt {p d v k L : Nat} (evenL : L % 2 = 0) (hi : p < 2*L)
    (hk : 0 < k) (odd : (v*d) % 2 = 1) (form : p+1 = 2^k * (v*d)) :
    0 < d ∧ d < L := by
  have dv : 0 < d := by
    by_cases e : d = 0
    · rw [e,Nat.mul_zero] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have vv : 0 < v := by
    by_cases e : v = 0
    · rw [e,Nat.zero_mul] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have bound := WitegFiniteAbundance.odd_part_lt_slab hk evenL odd form hi
  exact ⟨dv,Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d vv) bound⟩
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {candidates : List (Nat × Nat)}
    {L m d a b : Nat} {r : Fraction} (evenL : L % 2 = 0)
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (parent : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ ∃ k v, 0 < k ∧
      (v*cost p) % 2 = 1 ∧ p+1 = 2^k*(v*cost p))
    (coverage : ∀ p ∈ pending, p < 2*L → (p,cost p) ∈ candidates) :
    let later := future L pending
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm (pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  let actual := pairs cost L pending
  let later := future L pending
  have part : pending.Perm (actual.map Prod.fst ++ later) := by
    simpa only [actual,later,ids] using split L pending
  have actual_mem {p : Nat} (h : p ∈ slab L pending) : p ∈ pending ∧ p < 2*L :=
    ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  have tail_mem (p : Nat) (hp : p ∈ later) : p ∈ pending ∧ 2*L ≤ p := by
    have h := List.mem_filter.mp hp
    exact ⟨h.1,by simpa using h.2⟩
  have original := (List.nodup_append.mp pool).2.1
  have slab_fresh : (slab L pending).Nodup := List.filter_sublist.nodup original
  have inject : Function.Injective (fun p : Nat => (p,cost p)) := by
    intro a b h
    exact congrArg Prod.fst h
  have dist : actual.Nodup := slab_fresh.map inject
  have covered : actual ⊆ candidates := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pv,ph⟩ := actual_mem hp
    exact coverage p pv ph
  have small (t : Nat) (ht : t ∈ actual.map Prod.snd) : 0 < t ∧ t < L := by
    rw [show actual.map Prod.snd = (slab L pending).map cost from costs _ _ _] at ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨pv,ph⟩ := actual_mem hp
    obtain ⟨_,k,v,hk,odd,form⟩ := ground p pv
    exact cost_lt evenL ph hk odd form
  have res (q : Nat) (hq : q ∈ pending) := resources q (List.mem_append_right _ hq)
  obtain ⟨chosen,mem,perm,one,ledger,order,nodup,origin,bal⟩ :=
    WitegBalancedChild.exists_child balance pool part
      (fun q hq => (resources q (List.mem_append_left _ hq)).1)
      (fun q hq => (resources q (List.mem_append_left _ hq)).2)
      dist covered small (fun q hq => (ground q (part.mem_iff.mpr hq)).1)
      (fun q hq => (res q (part.mem_iff.mpr hq)).2) (partition_ledger cost L parent)
  refine ⟨chosen,mem,perm,one,ledger,order,nodup,?_,sorted.filter _,tail_mem,bal⟩
  intro q hq
  rcases List.mem_append.mp hq with tagged | futureMember
  · rcases origin q tagged with fresh | old
    · exact res q (part.mem_iff.mpr (List.mem_append_left _ fresh))
    · exact resources q (List.mem_append_left _ old)
  · exact res q (tail_mem q futureMember).1
end WitegSlabPartition
end

section
namespace WitegCoveredSlab
open WitegBalance WitegForest WitegChildState
private theorem mem_dvd {p : Nat} {xs : List Nat} (hp : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with h|h
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)
theorem below_z {p k i j c w z L Z : Nat} (hp : 3 < p) (hk : 0 < k)
    (prime : ∀ t, t ∣ p → t=1 ∨ t=p) (hi : p < 2*L) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (form : p+1 = 2^k * (w^i * (z^j*c))) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      have supply : 2*z ∣ p+1 := by
        refine ⟨2^k*(w^i*(z^j*c)),?_⟩
        rw [form,Nat.pow_succ 2,Nat.pow_succ z]
        ac_rfl
      rcases cut with ordinary | ⟨residue,extended⟩
      · have lower := Nat.le_of_dvd (Nat.succ_pos p) supply
        omega
      · have lower := WitegDonorFilter.large_z_donor hp residue prime supply
        omega
theorem candidates (cost : Nat → Nat) {tags pending : List Nat} {w z L Z : Nat}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    ∀ p ∈ pending, p < 2*L → (p,cost p) ∈
      WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w) := by
  intro p hp hi
  obtain ⟨lo,permitted,k,i,j,hk,odd,form⟩ := ground p hp
  have prime := (resources p (List.mem_append_right _ hp)).2
  have jzero := below_z (by omega : 3 < p) hk prime hi zlo cut form
  have trueOdd : (w^i*cost p)%2=1 := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using odd
  have trueForm : p+1=2^k*(w^i*cost p) := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using form
  have small := WitegSlabPartition.cost_lt evenL hi hk trueOdd trueForm
  have independent : Nat.Coprime (cost p) pending.prod := by
    have h := WitegFiniteAbundance.costs_coprime_vertices (L := L) (costs := [cost p])
      (vertices := pending) (by simpa using small) (fun q hq => (ground q hq).1)
      (fun q hq => (resources q (List.mem_append_right _ hq)).2)
    simpa using h
  have charge := mem_dvd (List.mem_map.mpr ⟨p,hp,rfl⟩ : cost p ∈ pending.map cost)
  exact WitegFiniteAbundance.slabCandidates_complete evenL hw small.1 hk trueOdd trueForm lo hi
    permitted (fun q hq => (resources q (List.mem_append_left _ hq)).1)
    (fun q hq => (resources q (List.mem_append_left _ hq)).2)
    (independent.dvd_of_dvd_mul_right (Nat.dvd_trans charge ledger))
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {w z L Z m d a b : Nat} {r : Fraction}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    let later := WitegSlabPartition.future L pending
    let cs := WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w)
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod cs,
      chosen.Perm (WitegSlabPartition.pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  apply WitegSlabPartition.advance cost evenL balance pool sorted resources ledger
  · intro p hp
    obtain ⟨lo,_,k,i,j,hk,odd,form⟩ := ground p hp
    exact ⟨lo,k,w^i*z^j,hk,by simpa only [Nat.mul_assoc] using odd,
      by simpa only [Nat.mul_assoc] using form⟩
  · exact candidates cost evenL largeL hw zlo cut resources ledger ground
end WitegCoveredSlab
end

section
namespace WitegSlabJump
private theorem product_le_shifted (xs : List Nat) :
    xs.prod ≤ (xs.map Nat.succ).prod := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih => exact Nat.mul_le_mul (Nat.le_succ p) ih
theorem strict_of_balance {x y a b : Nat} {xs : List Nat} (hx : 0 < x)
    (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) : x < y := by
  have hp := List.prod_pos_iff_forall_pos_nat.mpr positive
  have h₁ : x * b * xs.prod < x * a * xs.prod :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ha hx) hp
  have h₂ : x * a * xs.prod ≤ x * a * (xs.map Nat.succ).prod :=
    Nat.mul_le_mul_left _ (product_le_shifted xs)
  have h : x * b * xs.prod < y * b * xs.prod := by
    rw [← balance]
    exact Nat.lt_of_lt_of_le h₁ h₂
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h)
theorem factor_strict_of_balance {x y a b p : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ q ∈ xs, 0 < q)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) (mem : p ∈ xs) :
    x * (p+1) < y * p := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  apply strict_of_balance (xs := before ++ after) (a := a) (b := b)
    (Nat.mul_pos hx (Nat.succ_pos _)) ha
  · intro q hq
    apply positive q
    simpa only [List.mem_append, List.mem_cons] using
      (List.mem_append.mp hq).imp_right (fun h => Or.inr h)
  · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at balance ⊢
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
theorem covers_remaining {L x y a b : Nat} {xs : List Nat}
    (hx : 0 < x) (ha : b < a) (positive : ∀ p ∈ xs, 0 < p)
    (lower : ∀ p ∈ xs, L ≤ p)
    (balance : x * a * (xs.map Nat.succ).prod = y * b * xs.prod) :
    ∀ p ∈ xs, jump L x y ≤ p := by
  intro p hp
  have below := strict_of_balance hx ha positive balance
  have fits := factor_strict_of_balance hx ha positive balance hp
  have cutoff := WitegFiniteAbundance.abundance_gap_minimum below fits
  have dyadic := Nat.log2_self_le (Nat.succ_ne_zero (x / (y - x)))
  exact Nat.max_le.mpr ⟨lower p hp, Nat.le_trans dyadic cutoff⟩
end WitegSlabJump
end

section
namespace WitegBalanceJump
open WitegForest WitegBalance
theorem even_cutoff {L x y : Nat} (lo : 2 ≤ L) (even : L%2=0) :
    WitegSlabJump.jump L x y % 2 = 0 := by
  unfold WitegSlabJump.jump
  generalize (x / (y-x) + 1).log2 = k
  cases k with
  | zero =>
    rw [Nat.pow_zero,Nat.max_eq_left (by omega)]
    exact even
  | succ k =>
    rw [Nat.pow_succ]
    rcases Nat.le_total (2^k*2) L with h | h
    · rw [Nat.max_eq_left h]; exact even
    · rw [Nat.max_eq_right h]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
theorem covers {r : Fraction} {pending : List Nat} {m d a b L : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (targetPos : 0 < a)
    (lower : ∀ p ∈ pending, L ≤ p) :
    ∀ p ∈ pending, WitegSlabJump.jump L (r.num*b) (r.den*a) ≤ p := by
  have ppos := List.prod_pos_iff_forall_pos_nat.mpr h.positive
  have right := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos targetPos h.denominator) ppos) h.ratio.stored_pos
  have ratioPos : 0 < r.num := by
    by_cases e : r.num = 0
    · have eq := h.ratio.cross
      rw [e,Nat.zero_mul] at eq
      omega
    · exact Nat.pos_of_ne_zero e
  apply WitegSlabJump.covers_remaining (Nat.mul_pos ratioPos h.targetDenominator) strict h.positive lower
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using WitegBalance.cross h
end WitegBalanceJump
end

section
namespace WitegGenuineDispatch
open WitegForest WitegBalance WitegChildState WitegTreeTraversal
structure Live (c : Config) (z m d : Nat) (cost : Nat → Nat) (s : State) (pending : List Nat) : Prop where
  large : 3 < s.lower
  even : s.lower%2=0
  balance : Balanced s.ratio pending m d target.num target.den
  pool : (s.tags ++ pending).Nodup
  sorted : pending.Pairwise (· < ·)
  resources : ∀ q ∈ s.tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q
  sizes : ∀ q ∈ s.tags ++ pending, 2 ≤ q
  ledger : (pending.map cost).prod ∣ s.tags.prod*pending.prod
  ground : ∀ p ∈ pending, s.lower ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
    ∃ k i j, 0 < k ∧ (c.w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(c.w^i*(z^j*cost p))
abbrev lowerAt (s : State) :=
  WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)
private def child (s : State) (L : Nat) (chosen : List Pair) : State :=
  ⟨2*L,nextTags s.tags chosen,s.ratio.mul (Fraction.product ((chosen.map Prod.fst).map factor))⟩
private def entry (s : State) (L : Nat) (chosen : List Pair) : Option State :=
  let (rem, keep) := kept s.tags chosen
  let ps := chosen.map Prod.fst
  if rem != 1 then none else
    some ⟨2*L,(ps ++ keep).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩
private theorem successful {s : State} {L : Nat} {chosen : List Pair}
    (one : (kept s.tags chosen).1 = 1) : entry s L chosen = some (child s L chosen) := by
  cases he : kept s.tags chosen with
  | mk rem keep =>
    have hr : rem = 1 := by simpa only [he] using one
    subst rem
    simp only [entry,child,nextTags,he]
    rfl
private theorem expansion {c : Config} {s : State} {cs : List (Option State)}
    (branch : dispatch c s = .children cs) :
    (¬ (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)) ∧
    cs = ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s))) := by
  change (if !s.ratio.lt target then .lower else
    if (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target then .upper else
    if (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z) then .cutoff else
    .children ((WitegFiniteAbundance.admissibleChoices s.tags.prod
      (candidates c (lowerAt s) s.tags)).map (entry s (lowerAt s)))) =
      WitegTreeTraversal.Decision.children cs at branch
  split at branch
  · cases branch
  · split at branch
    · cases branch
    · by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
      · rw [if_pos hit] at branch
        cases branch
      · rw [if_neg hit] at branch
        exact ⟨hit,(WitegTreeTraversal.Decision.children.inj branch).symm⟩
theorem next_sizes {tags : List Nat} {chosen : List Pair}
    (old : ∀ p ∈ tags, 2 ≤ p) (fresh : ∀ p ∈ chosen.map Prod.fst, 2 ≤ p)
    (prime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (paid : (chosen.map Prod.snd).prod ∣ tags.prod) :
    ∀ q ∈ nextTags tags chosen, 2 ≤ q := by
  have quotient : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm,Nat.mul_div_cancel' paid]⟩
  have keptSub := (WitegTagConsume.consume_exact
    (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (old q hq)) prime quotient).2.2
  intro q hq
  rw [nextTags,List.mem_mergeSort,List.mem_append] at hq
  rcases hq with processed | keptMem
  · exact fresh q processed
  · exact old q (keptSub.subset (by simpa using keptMem))
theorem selected_parent {chosen : List Pair} {L : Nat} {cost : Nat → Nat} {pending : List Nat}
    (h : chosen.Perm (WitegSlabPartition.pairs cost L pending)) {p : Nat}
    (mem : p ∈ chosen.map Prod.fst) : p ∈ pending := by
  have hq := (h.map Prod.fst).mem_iff.mp mem
  simp only [WitegSlabPartition.pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq] at hq
  exact (List.mem_filter.mp hq).1
theorem child_exists {c : Config} {z m d : Nat} {cost : Nat → Nat} {s : State}
    {pending : List Nat} {cs : List (Option State)}
    (live : Live c z m d cost s pending) (strict : d < m) (hw : 2 ≤ c.w)
    (zlo : c.Z ≤ z) (residue : c.residue = true → z%3=2)
    (expanded : dispatch c s = .children cs) :
    ∃ t, some t ∈ cs ∧ t.lower = 2*lowerAt s ∧ t.tags.Pairwise (· ≤ ·) ∧
      Live c z m d cost t (WitegSlabPartition.future (lowerAt s) pending) := by
  let L := lowerAt s
  have old : s.lower ≤ L := Nat.le_max_left ..
  have newLarge : 3 < L := Nat.lt_of_lt_of_le live.large old
  have newEven : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have lower : ∀ p ∈ pending, L ≤ p := WitegBalanceJump.covers live.balance strict
    (by decide) (fun p hp => (live.ground p hp).1)
  obtain ⟨before,list⟩ := expansion expanded
  have cut : L<c.Z ∨ (z%3=2 ∧ 2*L ≤ 4*c.Z-1) := by
    cases mode : c.residue with
    | false => exact Or.inl (by simpa only [mode,Bool.false_eq_true,↓reduceIte,Nat.not_le] using before)
    | true => exact Or.inr ⟨residue mode, by simpa only [mode,↓reduceIte,Nat.not_lt] using before⟩
  obtain ⟨chosen,mem,perm,one,ledger,order,pool,resources,sorted,futureMember,balance⟩ :=
    WitegCoveredSlab.advance cost newEven newLarge hw zlo cut live.balance live.pool live.sorted
      live.resources live.ledger (fun p hp => ⟨lower p hp,(live.ground p hp).2⟩)
  refine ⟨child s L chosen,?_,rfl,order,?_⟩
  · rw [list]
    exact List.mem_map.mpr ⟨chosen,mem,successful one⟩
  · refine ⟨by change 3 < 2*L; omega, by change (2*L)%2=0; omega, balance,pool,sorted,
      resources,?_,ledger,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with tag | later
      · exact next_sizes (fun p hp => live.sizes p (List.mem_append_left _ hp))
          (fun p hp => live.sizes p (List.mem_append_right _ (selected_parent perm hp)))
          (fun p hp => (live.resources p (List.mem_append_left _ hp)).2)
          (of_decide_eq_true (List.mem_filter.mp mem).2) q tag
      · exact live.sizes q (List.mem_append_right _ (futureMember q later).1)
    · intro p hp
      obtain ⟨parentMem,nextBound⟩ := futureMember p hp
      exact ⟨nextBound,(live.ground p parentMem).2⟩
end WitegGenuineDispatch
end

section
namespace WitegRegisteredLive
open WitegForest WitegGenuineDispatch
theorem initial {n w z : ℕ} (c : Config) (base : c.w=w) (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let u := 2^n.factorization 2
    let v := w^n.factorization w
    let t := z^n.factorization z
    Live c z ((u+1)*(v+1)*(t+1)) (u*v*t) (fun p => OrdinaryProduct.strip w z (p+1))
      ⟨2048,[31,223,607],Fraction.one⟩ (WitegRegisteredStart.pending n w z) := by
  obtain ⟨sorted,distinct,prime,ledger,actual⟩ :=
    WitegRegisteredStart.initial_state unit rep wlo whi zlo forced small binary
  obtain ⟨_,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨_,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  refine ⟨by decide,by decide,WitegRegisteredBalance.from_registered unit rep wlo whi zlo forced binary,
    distinct,sorted.pairwise,?_,?_,ledger,?_⟩
  · intro q hq
    exact ⟨(prime q hq).1.pos,fun t => (Nat.dvd_prime (prime q hq).1).mp⟩
  · exact fun q hq => (prime q hq).1.two_le
  · intro p hp
    obtain ⟨lo,even,_,_,allowed⟩ := actual p hp
    obtain ⟨hk,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    rw [base]
    exact ⟨(by decide : 2048 ≤ 2100).trans lo,allowed,(p+1).factorization 2,
      (p+1).factorization w,(p+1).factorization z,hk,odd,form⟩
end WitegRegisteredLive
end

section
namespace WitegForest.Fraction
theorem value_add {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    value (x.add y) = value x + value y := by
  have h := value_eq_mkRat (add_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)
  unfold value at *
  simpa only [Rat.mkRat_add_mkRat _ _ (Nat.ne_of_gt hx) (Nat.ne_of_gt hy),
    Int.natCast_add,Int.natCast_mul] using h
theorem value_sub {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den)
    (order : y.num*x.den ≤ x.num*y.den) : value (x.sub y) = value x - value y := by
  rw [value_eq_mkRat (sub_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)]
  have xi : (x.den : Int) ≠ 0 := by omega
  have yi : (y.den : Int) ≠ 0 := by omega
  simp only [value, ← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ xi yi,
    Int.ofNat_sub order, Int.natCast_mul]
def reciprocalSum : List Nat → Rat
  | [] => 0
  | p :: ps => value ⟨1,p⟩ + reciprocalSum ps
theorem inverse_fold (xs : List Nat) (acc : Fraction)
    (positive : ∀ p ∈ xs, 0 < p) (init : 0 < acc.den) :
    let out := xs.foldl (fun x p => x.add ⟨1,p⟩) acc
    0 < out.den ∧ value out = value acc + reciprocalSum xs := by
  induction xs generalizing acc with
  | nil => simp [reciprocalSum,init]
  | cons p ps ih =>
    have hp : 0 < p := positive p (by simp)
    have h := ih (acc.add ⟨1,p⟩) (fun q hq => positive q (List.mem_cons_of_mem _ hq))
      (add_rep (n := acc.num) (d := acc.den) (m := 1) (f := p)
        ⟨init,init,rfl⟩ ⟨hp,hp,rfl⟩).stored_pos
    simpa only [List.foldl_cons, reciprocalSum, value_add init (show 0 < (⟨1,p⟩ : Fraction).den from hp), Rat.add_assoc] using h
end WitegForest.Fraction
end

section
namespace WitegForest.Fraction
def tailMultiplier (tail : Fraction) : Fraction := ⟨tail.den, tail.den - tail.num⟩
theorem tailMultiplier_value {tail : Fraction} (small : tail.lt one = true) :
    0 < (tailMultiplier tail).den ∧
      value (tailMultiplier tail) = (1 - value tail)⁻¹ := by
  have h : tail.num < tail.den := by simpa [lt,one] using small
  have hd : (tail.den : Int) ≠ 0 := by omega
  have diff : ((tail.den-tail.num : Nat) : Int) = (tail.den : Int) - tail.num :=
    Int.ofNat_sub (Nat.le_of_lt h)
  have unit : (1 : Rat) = Rat.divInt 1 1 := by decide +kernel
  have rem : (1 : Rat) - value tail = Rat.divInt (tail.den-tail.num : Int) tail.den := by
    rw [unit,value,← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ (by decide) hd]
    simp only [Int.one_mul, Int.mul_one]
  refine ⟨by change 0 < tail.den-tail.num; omega, ?_⟩
  rw [rem, Rat.inv_divInt]
  change mkRat (tail.den : Int) (tail.den-tail.num) =
    Rat.divInt tail.den ((tail.den : Int)-tail.num)
  rw [← diff, Rat.divInt_ofNat]
end WitegForest.Fraction
end

section
namespace WitegForest.ConfigBudget
open WitegForest Fraction
def kLimit (Z : Nat) := max 100 (Z.log2+13)
def iLimit (w Z : Nat) := max 5 ((Z.log2+13)/w.log2)
def powers (w Z : Nat) := (List.range (iLimit w Z+1)).map (w ^ ·)
def inverseSum (w Z : Nat) : Fraction :=
  (powers w Z).foldl (fun a p => a.add ⟨1,p⟩) ⟨0,1⟩
def infinite (w : Nat) : Fraction := ⟨w,w-1⟩
def raw (w Z : Nat) : Fraction :=
  ((⟨2*w,(w-1)*(Z-1)⟩ : Fraction).add
    ((⟨2,1⟩ : Fraction).mul ((infinite w).sub (inverseSum w Z)))).add
    ((⟨2,2^(kLimit Z)⟩ : Fraction).mul (inverseSum w Z))
def correction (Z : Nat) : Mode → Fraction
  | .ordinary => ⟨0,1⟩
  | .parity => ⟨4,3*Z⟩
  | .sixHoles => ⟨1365,1024*Z⟩
theorem valid_iff (w e : Nat) (mode : Mode) :
    (makeConfig w e mode).valid = true ↔
      1 < w ∧ 1 < 2^e ∧ ((infinite w).lt (inverseSum w (2^e))) = false ∧
      (correction (2^e) mode).lt (raw w (2^e)) = true ∧
      ((raw w (2^e)).sub (correction (2^e) mode)).lt one = true := by
  change (decide (w>1) && decide (2^e>1) && !((infinite w).lt (inverseSum w (2^e))) &&
    (correction (2^e) mode).lt (raw w (2^e)) &&
    ((raw w (2^e)).sub (correction (2^e) mode)).lt one) = true ↔ _
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,and_assoc]
private theorem pos_mul {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.mul b).den := (mul_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem pos_add {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.add b).den := (add_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem pos_sub {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.sub b).den := (sub_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos
private theorem inverse_sum_values (w Z : Nat) (hw : 0 < w) :
    0 < (inverseSum w Z).den ∧ value (inverseSum w Z) = reciprocalSum (powers w Z) := by
  have hp (p : Nat) (h : p ∈ powers w Z) : 0 < p := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos hw
  have r := inverse_fold (powers w Z) ⟨0,1⟩ hp (by decide)
  have z : value ⟨0,1⟩ = 0 := by decide +kernel
  simpa only [inverseSum,z,Rat.zero_add] using r
def budgetValue (w Z : Nat) : Rat :=
  value ⟨2*w,(w-1)*(Z-1)⟩ +
    value ⟨2,1⟩ * (value (infinite w) - reciprocalSum (powers w Z)) +
    value ⟨2,2^(kLimit Z)⟩ * reciprocalSum (powers w Z)
theorem corrected_budget (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    0 < (makeConfig w e mode).tailCap.den ∧
      value (makeConfig w e mode).tailCap =
        (1 - (budgetValue w Z - value (correction Z mode)))⁻¹ := by
  let Z := 2^e
  obtain ⟨hw,hZ,order,corr,small⟩ := (valid_iff w e mode).mp ok
  change (infinite w).lt (inverseSum w Z) = false at order
  change (correction Z mode).lt (raw w Z) = true at corr
  change ((raw w Z).sub (correction Z mode)).lt one = true at small
  have hwp : 0 < w-1 := by omega
  have hzp : 0 < Z-1 := by change 0 < 2^e-1; omega
  have hi : 0 < (infinite w).den := hwp
  obtain ⟨hs,es⟩ := inverse_sum_values w Z (by omega)
  have diffPos := pos_sub hi hs
  have a : 0 < (⟨2*w,(w-1)*(Z-1)⟩ : Fraction).den := Nat.mul_pos hwp hzp
  have b : 0 < (⟨2,1⟩ : Fraction).den := by decide
  have c : 0 < (⟨2,2^(kLimit Z)⟩ : Fraction).den := Nat.two_pow_pos _
  have rawPos : 0 < (raw w Z).den := pos_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs)
  have corPos : 0 < (correction Z mode).den := by cases mode <;> simp [correction,Z]
  have o : (inverseSum w Z).num*(infinite w).den ≤ (infinite w).num*(inverseSum w Z).den := by
    simpa only [Fraction.lt,decide_eq_false_iff_not,Nat.not_lt] using order
  have oc : (correction Z mode).num*(raw w Z).den ≤ (raw w Z).num*(correction Z mode).den :=
    Nat.le_of_lt (by simpa only [Fraction.lt,decide_eq_true_eq] using corr)
  have rv : value (raw w Z) = budgetValue w Z := by
    unfold raw budgetValue
    rw [value_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs),value_add a (pos_mul b diffPos),
      value_mul b diffPos,value_mul c hs,value_sub hi hs o,es]
  change 0 < (tailMultiplier ((raw w Z).sub (correction Z mode))).den ∧
    value (tailMultiplier ((raw w Z).sub (correction Z mode))) = _
  have result := tailMultiplier_value small
  rw [value_sub rawPos corPos oc,rv] at result
  exact result
end WitegForest.ConfigBudget
end

section
namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget
def geom (r : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => geom r n + r^n
def budget (K I : Nat) (r s : Rat) : Rat :=
  2*(1/(1-r))*(s/(1-s)) + 2*(1/(1-r)-geom r (I+1)) + 2*(1/2:Rat)^K*geom r (I+1)
private theorem pow_reciprocal (x : Rat) (n : Nat) : (1/x)^n = 1/(x^n) := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_comm _ _
private theorem reciprocal_append (a b : List Nat) :
    reciprocalSum (a++b) = reciprocalSum a + reciprocalSum b := by
  induction a with
  | nil => exact (Rat.zero_add _).symm
  | cons v vs ih => simp only [List.cons_append,reciprocalSum,ih,Rat.add_assoc]
theorem finite_powers (w n : Nat) :
    reciprocalSum ((List.range n).map (w^·)) = geom (1/(w:Rat)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,reciprocal_append,ih,geom,pow_reciprocal]
    simp only [List.map_cons,List.map_nil,reciprocalSum,Rat.add_zero,value_eq_div,Rat.natCast_pow]
    rfl
private theorem sub_one_cast {n : Nat} (h : 1<n) : (n:Rat)-1 = ((n-1:Nat):Rat) := by
  have hn : n-1+1=n := by omega
  have hcast : ((n-1:Nat):Rat)+1=(n:Rat) := (Rat.natCast_add (n-1) 1).symm.trans (congrArg (fun k : Nat => (k:Rat)) hn)
  rw [←hcast,Rat.add_sub_cancel]
private theorem reciprocal_constants {n : Nat} (h : 1<n) :
    1/(1-1/(n:Rat))=(n:Rat)/((n-1:Nat):Rat) ∧
    (1/(n:Rat))/(1-1/(n:Rat))=1/((n-1:Nat):Rat) := by
  let x : Rat := n
  let m : Rat := (n-1:Nat)
  have xn : x ≠ 0 := fun hx => by have := Rat.natCast_eq_zero_iff.mp hx; omega
  have mn : m ≠ 0 := fun hm => by have := Rat.natCast_eq_zero_iff.mp hm; omega
  have diff : x-1=m := sub_one_cast h
  have prod : (1-1/x)*x=m := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  have inv : (1-1/x)⁻¹=x/m := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.div_def x m, ← Rat.mul_assoc,prod, Rat.mul_inv_cancel m mn]
  constructor
  · change 1/(1-1/x) = x/m
    rw [Rat.div_def,Rat.one_mul,inv]
  · change (1/x)/(1-1/x) = 1/m
    rw [Rat.div_def _ (1-1/x),inv,Rat.div_def x m,←Rat.mul_assoc,Rat.div_mul_cancel xn,Rat.div_def]
def explicitBudget (w Z K I : Nat) : Rat :=
  let s := reciprocalSum ((List.range (I+1)).map (w^·))
  value ⟨2*w,(w-1)*(Z-1)⟩ + value ⟨2,1⟩*(value ⟨w,w-1⟩-s) + value ⟨2,2^K⟩*s
theorem explicit_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) (K I : Nat) :
    explicitBudget w Z K I = budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  unfold explicitBudget budget
  rw [finite_powers,(reciprocal_constants hw).1,(reciprocal_constants hZ).2,pow_reciprocal]
  have invone : (1:Rat)⁻¹=1 := by decide +kernel
  simp only [value_eq_div,Rat.natCast_mul,Rat.natCast_pow,Rat.div_def,
    Rat.natCast_ofNat,Rat.inv_mul_rev,Rat.one_mul,invone,Rat.mul_one]
  have swap (a b c : Rat) : a*(b*c)=b*(a*c) := by
    rw [←Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
  simp only [Rat.mul_comm, swap]
theorem budgetValue_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) :
    budgetValue w Z = budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) :=
  explicit_eq hw hZ (kLimit Z) (iLimit w Z)
def correctionValue (Z : Nat) : Mode → Rat
  | .ordinary => 0
  | .parity => 4/(3*(Z:Rat))
  | .sixHoles => (1365/1024:Rat)*(1/(Z:Rat))
theorem correction_eq (Z : Nat) (mode : Mode) : value (correction Z mode) = correctionValue Z mode := by
  cases mode with
  | ordinary => change value ⟨0,1⟩ = 0; decide +kernel
  | parity =>
    change value ⟨4,3*Z⟩ = 4/(3*(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    rfl
  | sixHoles =>
    change value ⟨1365,1024*Z⟩ = (1365/1024:Rat)*(1/(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    change 1365*((Z:Rat)⁻¹*(1024:Rat)⁻¹) = (1365*(1024:Rat)⁻¹)*(Z:Rat)⁻¹
    rw [Rat.mul_assoc, Rat.mul_comm (Z:Rat)⁻¹]
theorem tailCap_eq (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    value (makeConfig w e mode).tailCap =
      (1-(budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode))⁻¹ := by
  obtain ⟨hw,hZ,_⟩ := (valid_iff w e mode).mp ok
  exact (corrected_budget w e mode ok).2.trans (by rw [budgetValue_eq hw hZ,correction_eq])
end WitegForest.BudgetGeometric
end

section
namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget
theorem corrected_lt_one (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode < 1 := by
  let Z := 2^e
  let t := (raw w Z).sub (correction Z mode)
  let D := budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode
  change D<1
  have valid := (valid_iff w e mode).mp ok
  have small : t.lt one = true := valid.2.2.2.2
  have order : t.num < t.den := by simpa [Fraction.lt,one] using small
  have num : 0 < (makeConfig w e mode).tailCap.num := by change 0<t.den; omega
  have den := (corrected_budget w e mode ok).1
  have cap_pos : 0 < value (makeConfig w e mode).tailCap := by
    rw [value_eq_div,Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr num) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr den))
  have eq : value (makeConfig w e mode).tailCap = (1-D)⁻¹ := tailCap_eq w e mode ok
  have diff : 0<1-D := Rat.inv_pos.mp (eq ▸ cap_pos)
  have enlarged : 0+D < (1-D)+D := Rat.add_lt_add_right.mpr diff
  simpa only [Rat.zero_add,Rat.sub_add_cancel] using enlarged
end WitegForest.BudgetGeometric
end

section
namespace WitegTerminalEuler
open WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
def cost (p : Nat) : Rat := 2/((p+1:Nat):Rat)
def mass : List Nat → Rat
  | [] => 0
  | p::ps => cost p + mass ps
private theorem cost_pos (p : Nat) : 0<cost p := by
  rw [cost,Rat.div_def]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
private theorem cap_one {p : Nat} (hp : 1<p) : 1≤cap p := by
  have v : 0<((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right (c:=((p-1:Nat):Rat)) _ v
  rw [Rat.one_mul,cap,Rat.div_mul_cancel (Rat.ne_of_gt v)]
  exact Rat.natCast_le_natCast.mpr (by omega)
private theorem cap_identity {p : Nat} (hp : 1<p) : cap p*(1-cost p)=1 := by
  let x : Rat := ((p+1:Nat):Rat)
  let y : Rat := ((p-1:Nat):Rat)
  have xn : x≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have yn : y≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have eq : y+2=x := (Rat.natCast_add (p-1) 2).symm.trans (congrArg (fun n : Nat => (n:Rat)) (by omega : p-1+2=p+1))
  have diff : x-2=y := by rw [←eq, Rat.add_sub_cancel]
  have back : (1-2/x)*x=y := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,Rat.neg_mul,Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  change (x/y)*(1-2/x)=1
  calc (x/y)*(1-2/x) = ((1-2/x)*x)*y⁻¹ := by rw [Rat.div_def x y]; ac_rfl
       _ = 1 := by rw [back,Rat.mul_inv_cancel y yn]
private theorem first_order_step {a b : Rat} (ha : 0≤a) (hb : 0≤b) :
    1-(a+b) ≤ (1-a)*(1-b) := by
  have expand : (1-a)*(1-b) = (1-(a+b))+a*b := by
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.one_mul,Rat.mul_one,
      Rat.neg_mul,Rat.mul_neg,Rat.neg_neg,Rat.neg_add]
    ac_rfl
  rw [expand]
  have h : (1-(a+b))+0 ≤ (1-(a+b))+a*b := Rat.add_le_add_left.mpr (Rat.mul_nonneg ha hb)
  simpa only [Rat.add_zero] using h
private theorem mass_nonneg (xs : List Nat) : 0≤ mass xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih => exact Rat.add_nonneg (Rat.le_of_lt (cost_pos p)) ih
private theorem product_nonneg {xs : List Nat} (valid : ∀p∈xs, 1<p) : 0≤product cap xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    exact Rat.mul_nonneg (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p (by simp))))
      (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))
private theorem first_order {xs : List Nat} (valid : ∀p∈xs, 1<p) :
    product cap xs*(1-mass xs) ≤ 1 := by
  induction xs with
  | nil => decide +kernel
  | cons p ps ih =>
    have vh := valid p (by simp)
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    let c := cap p
    let v := product cap ps
    calc product cap (p::ps)*(1-mass (p::ps)) ≤ (c*v)*((1-cost p)*(1-mass ps)) :=
           Rat.mul_le_mul_of_nonneg_left (first_order_step (Rat.le_of_lt (cost_pos p)) (mass_nonneg ps)) (product_nonneg valid)
         _ = (cap p*(1-cost p))*(v*(1-mass ps)) := by dsimp [c]; ac_rfl
         _ ≤ 1 := by rw [cap_identity vh,Rat.one_mul]; exact ih vt
theorem omitted_product {xs : List Nat} {D : Rat} (valid : ∀p∈xs, 1<p)
    (covered : mass xs≤D) (small : D<1) : product cap xs ≤ 1/(1-D) := by
  have diff : 0<1-D := (Rat.lt_iff_sub_pos D 1).mp small
  apply Rat.le_of_mul_le_mul_right (c:=1-D) _ diff
  rw [Rat.div_mul_cancel (Rat.ne_of_gt diff)]
  have order : 1-D ≤ 1-mass xs := by
    simp only [Rat.sub_eq_add_neg]
    exact Rat.add_le_add_left.mpr (Rat.neg_le_neg covered)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left order (product_nonneg valid)) (first_order valid)
private theorem product_one_le {xs : List Nat} (valid : ∀ p∈xs, 1<p) : 1≤product cap xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    have h := Rat.mul_le_mul_of_nonneg_right (cap_one (valid p (by simp))) (product_nonneg vt)
    rw [Rat.one_mul] at h
    exact Rat.le_trans (ih vt) h
private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : product cap xs = product cap ys := by
  induction h with
  | nil => rfl
  | cons p h ih => exact congrArg (fun a => cap p*a) ih
  | swap p q xs => simp only [product]; ac_rfl
  | trans h i hx hy => exact hx.trans hy
private theorem prod_append (xs ys : List Nat) : product cap (xs++ys) = product cap xs*product cap ys := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons p ps ih => simp only [List.cons_append,product,ih,Rat.mul_assoc]
theorem known_product {actual catalog : List Nat} (distinct : actual.Nodup)
    (covered : ∀p∈actual, p∈catalog) (valid : ∀p∈catalog, 1<p) :
    product cap actual ≤ product cap catalog := by
  induction actual generalizing catalog with
  | nil => exact product_one_le valid
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have pm : p∈catalog := covered p (by simp)
    have tail_cov (q) (hq : q∈ps) : q∈catalog.erase p := by
      have ne : q≠p := fun e => fresh (e ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (covered q (List.mem_cons_of_mem _ hq))
    have ve (q) (hq : q∈catalog.erase p) := valid q (List.mem_of_mem_erase hq)
    rw [prod_perm (List.perm_cons_erase pm)]
    exact Rat.mul_le_mul_of_nonneg_left (ih nd tail_cov ve)
      (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p pm)))
theorem terminal_bound (actual catalog : List Nat) (distinct : actual.Nodup)
    (va : ∀p∈actual, 1<p) (vc : ∀p∈catalog, 1<p) {D : Rat}
    (hidden_mass : mass (actual.filter (fun p => !catalog.contains p))≤D) (small : D<1) :
    product cap actual ≤ product cap catalog*(1/(1-D)) := by
  let known := actual.filter (fun p => catalog.contains p)
  let hidden := actual.filter (fun p => !catalog.contains p)
  have nd : known.Nodup := distinct.sublist List.filter_sublist
  have cov (p) (hp : p∈known) : p∈catalog := List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have vh (p) (hp : p∈hidden) := va p (List.mem_filter.mp hp).1
  have hk := known_product nd cov vc
  have ho := omitted_product vh hidden_mass small
  have all : product cap actual = product cap known*product cap hidden :=
    (prod_perm (List.filter_append_perm (fun p => catalog.contains p) actual)).symm.trans (prod_append known hidden)
  rw [all]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk (product_nonneg vh))
    (Rat.mul_le_mul_of_nonneg_left ho (product_nonneg vc))
private theorem endpoints_eq (stripped : Nat → Nat) (pending : List Nat) (valid : ∀p∈pending, 2≤p) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending =
    product cap (pending.filter (fun p => decide (stripped p=1))) := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    by_cases h : stripped p=1
    · simp [product,h,Nat.max_eq_right (valid p (by simp)),ih vt]
    · simp [product,h,ih vt]
theorem endpoint_bound (stripped : Nat → Nat) (pending possible : List Nat)
    (w e : Nat) (mode : WitegForest.Mode) (ok : (WitegForest.makeConfig w e mode).valid=true)
    (distinct : pending.Nodup) (valid : ∀ p∈pending, 2≤p) (vc : ∀ p∈possible, 1<p)
    (hidden : mass ((pending.filter (fun p => decide (stripped p=1))).filter (fun p => !possible.contains p)) ≤
      WitegForest.BudgetGeometric.budget (WitegForest.ConfigBudget.kLimit (2^e))
        (WitegForest.ConfigBudget.iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) -
        WitegForest.BudgetGeometric.correctionValue (2^e) mode) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending ≤
      product cap possible * WitegForest.Fraction.value (WitegForest.makeConfig w e mode).tailCap := by
  rw [endpoints_eq stripped pending valid,WitegForest.BudgetGeometric.tailCap_eq w e mode ok]
  have hv (p) (hp : p∈pending.filter (fun p => decide (stripped p=1))) : 1<p :=
    valid p (List.mem_filter.mp hp).1
  have bound := terminal_bound _ possible (distinct.sublist List.filter_sublist) hv vc hidden
    (WitegForest.BudgetGeometric.corrected_lt_one w e mode ok)
  simpa only [Rat.div_def, Rat.one_mul] using bound
end WitegTerminalEuler
end

section
namespace WitegHiddenGeometric
open WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
theorem add_mono {a b c d : Rat} (h : a≤b) (g : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)
theorem mul_mono {a b c d : Rat} (h : a≤b) (g : c≤d) (hc : 0≤c) (hb : 0≤b) :
    a*c≤b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left g hb)
theorem pow_add (r : Rat) (a b : Nat) : r^(a+b) = r^a*r^b := by
  induction b with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
theorem geom_shift (r : Rat) (a b : Nat) : geom r (a+b) = geom r a+r^a*geom r b := by
  induction b with
  | zero => simp only [Nat.add_zero,geom,Rat.mul_zero,Rat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ,geom,ih,pow_add,geom,Rat.mul_add,Rat.add_assoc]
theorem geom_pos {r : Rat} (h : 0≤r) (n : Nat) : 0≤geom r n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg ih (Rat.pow_nonneg h)
theorem geom_le {r : Rat} (h : 0≤r) (hu : r<1) (n : Nat) : geom r n ≤ 1/(1-r) := by
  let t := 1/(1-r)
  have pd : 0<1-r := (Rat.lt_iff_sub_pos ..).mp hu
  have tp : 0≤t := by simpa only [t,Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr pd)
  have fixed : 1+r*t=t := by
    have eq : (1-r)*t=1 := by change (1-r)*(1/(1-r))=1; rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pd)]
    calc
      _ = (1-r)*t+r*t := congrArg (fun x => x+r*t) eq.symm
      _ = ((1-r)+r)*t := (Rat.add_mul ..).symm
      _ = t := by rw [Rat.sub_add_cancel,Rat.one_mul]
  induction n with
  | zero => exact tp
  | succ n ih =>
    have step : geom r (n+1) = 1+r*geom r n := by
      rw [Nat.add_comm,geom_shift]; simp only [geom,Rat.pow_zero,Rat.zero_add,Rat.pow_one]
    rw [step]
    change 1+r*geom r n ≤ t
    rw [←fixed]
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left ih h)
theorem shifted_le {r : Rat} (h : 0≤r) (hu : r<1) (s n : Nat) :
    r^s*geom r n ≤ 1/(1-r) - geom r s := by
  apply Rat.le_sub_iff.mpr
  rw [Rat.add_comm,←geom_shift]
  exact geom_le h hu _
theorem three_strips {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤ s) (s1 : s<1)
    (I K a b c d e f : Nat) :
    geom (1/2) a * geom r b * (s * geom s c) +
      geom (1/2) d * (r^(I+1) * geom r e) +
      (((1/2 : Rat)^K) * geom (1/2) f) * geom r (I+1) ≤ budget K I r s := by
  have half (n : Nat) : geom (1/2) n ≤ 2 := by
    have eq : 1/(1-1/2 : Rat)=2 := by decide +kernel
    have bound := geom_le (r:=(1/2:Rat)) (by decide +kernel) (by decide +kernel) n
    rwa [eq] at bound
  have two : (0:Rat)≤2 := by decide
  have rinv : 0 ≤ 1/(1-r) := Rat.le_trans (geom_pos r0 b) (geom_le r0 r1 b)
  have sterm := Rat.mul_le_mul_of_nonneg_left (geom_le s0 s1 c) s0
  have first := mul_mono (mul_mono (half a) (geom_le r0 r1 b) (geom_pos r0 b) two) sterm
    (Rat.mul_nonneg s0 (geom_pos s0 c)) (Rat.mul_nonneg two rinv)
  have second := mul_mono (half d) (shifted_le r0 r1 (I+1) e)
    (Rat.mul_nonneg (Rat.pow_nonneg r0) (geom_pos r0 e)) two
  have third := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (half f) (Rat.pow_nonneg (n:=K) (by decide +kernel : (0:Rat)≤1/2)))
    (geom_pos r0 (I+1))
  rw [Rat.mul_comm ((1/2:Rat)^K) 2] at third
  have combined := add_mono (add_mono first second) third
  simpa only [budget,Rat.div_def,Rat.one_mul] using combined
end WitegHiddenGeometric
end

section
namespace WitegHiddenBoxes
open WitegHiddenGeometric WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
abbrev Index := Nat × Nat × Nat
def weight (r s : Rat) (x : Index) := (1/2:Rat)^x.1 * r^x.2.1 * s^x.2.2
def val (w z : Nat) (x : Index) := 2^(x.1+1) * (w^x.2.1 * z^x.2.2)
def omitted (K I : Nat) (x : Index) : Prop := 0<x.2.2 ∨ I<x.2.1 ∨ K≤x.1
def sumBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x+sumBy f xs
theorem sum_append {α : Type} (f : α → Rat) (xs ys : List α) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append,sumBy,ih,Rat.add_assoc]
theorem sum_map {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    sumBy f (xs.map g)=sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sumBy,ih]
theorem sum_flat {α β : Type} (f : β → Rat) (g : α → List β) (xs : List α) :
    sumBy f (xs.flatMap g)=sumBy (fun x => sumBy f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,sum_append,ih,sumBy]
theorem sum_scale {α : Type} (f : α → Rat) (xs : List α) (c : Rat) :
    sumBy (fun x => c*f x) xs = c*sumBy f xs := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih => simp only [sumBy,ih,Rat.mul_add]
theorem range_geom (r : Rat) (n : Nat) : sumBy (fun j => r^j) (List.range n)=geom r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,sum_append,ih]; simp only [sumBy,Rat.add_zero,geom]
def box (o : Index) (a b c : Nat) : List Index :=
  (List.range a).flatMap fun k => (List.range b).flatMap fun i =>
    (List.range c).map fun j => (o.1+k,o.2.1+i,o.2.2+j)
theorem mem_box {o x : Index} {a b c : Nat}
    (hk : o.1 ≤ x.1 ∧ x.1 < o.1+a) (hi : o.2.1 ≤ x.2.1 ∧ x.2.1 < o.2.1+b)
    (hj : o.2.2 ≤ x.2.2 ∧ x.2.2 < o.2.2+c) : x ∈ box o a b c := by
  apply List.mem_flatMap.mpr
  refine ⟨x.1-o.1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨x.2.1-o.2.1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨x.2.2-o.2.2,List.mem_range.mpr (by omega),Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
theorem weight_box (r s : Rat) (o : Index) (a b c : Nat) :
    sumBy (weight r s) (box o a b c)=weight r s o * geom (1/2) a * geom r b * geom s c := by
  have term (k i j : Nat) : weight r s (o.1+k,o.2.1+i,o.2.2+j) =
      (weight r s o*(1/2:Rat)^k*r^i)*s^j := by
    simp only [weight,pow_add]; ac_rfl
  have layer (k : Nat) : sumBy (fun i => weight r s o * (1/2:Rat)^k * r^i * geom s c)
      (List.range b) = (weight r s o * geom s c * (1/2:Rat)^k) * geom r b := by
    have re (i : Nat) : weight r s o * (1/2:Rat)^k * r^i * geom s c =
        (weight r s o * geom s c * (1/2:Rat)^k)*r^i := by ac_rfl
    simp only [re,sum_scale,range_geom]
  have re (k : Nat) : weight r s o*geom s c*(1/2:Rat)^k*geom r b =
      (weight r s o*geom s c*geom r b)*(1/2:Rat)^k := by ac_rfl
  simp only [box,sum_flat,sum_map,term,sum_scale,range_geom,layer,re]
  ac_rfl
def boxes (K I n : Nat) := box (0,0,1) n n n ++ box (0,I+1,0) n n 1 ++ box (K,0,0) n (I+1) 1
theorem covers {x : Index} {K I n : Nat} (limit : x.1<n ∧ x.2.1<n ∧ x.2.2<n)
    (out : omitted K I x) : x∈boxes K I n := by
  by_cases j : 0<x.2.2
  · apply List.mem_append_left
    apply List.mem_append_left
    apply mem_box <;> dsimp <;> omega
  by_cases i : I<x.2.1
  · apply List.mem_append_left
    apply List.mem_append_right
    apply mem_box <;> dsimp <;> omega
  have k : K ≤ x.1 := by rcases out with h|h|h <;> omega
  apply List.mem_append_right
  apply mem_box <;> dsimp <;> omega
theorem boxes_le {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤ s) (s1 : s<1) (K I n : Nat) :
    sumBy (weight r s) (boxes K I n) ≤ budget K I r s := by
  rw [boxes,sum_append,sum_append,weight_box,weight_box,weight_box]
  simp only [weight,Rat.pow_zero,Rat.pow_one,Rat.one_mul,Rat.mul_one,
    show geom s 1=1 by simp only [geom,Rat.pow_zero,Rat.zero_add]]
  have left (x y t u : Rat) : x*y*t*u = y*t*(x*u) := by ac_rfl
  have mid (x y t : Rat) : x*y*t = y*(x*t) := by ac_rfl
  rw [left s,mid (r^(I+1))]
  exact three_strips r0 r1 s0 s1 I K n n n n n n
end WitegHiddenBoxes
end

section
namespace WitegHiddenSum
open WitegHiddenGeometric WitegHiddenBoxes WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
theorem weight_pos {r s : Rat} (r0 : 0≤r) (s0 : 0≤ s) (x : Index) : 0≤weight r s x :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel : (0:Rat)≤1/2)) (Rat.pow_nonneg r0))
    (Rat.pow_nonneg s0)
private theorem mass_erase {α : Type} [DecidableEq α] (f : α → Rat) (x : α) (xs : List α) (mem : x∈xs) :
    sumBy f xs=f x+sumBy f (xs.erase x) := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases h : y=x
    · subst y; rw [List.erase_cons_head]; rfl
    · have ne : x ≠ y := Ne.symm h
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using h)]
      simp only [sumBy,ih ((List.mem_cons.mp mem).resolve_left ne)]
      ac_rfl
private theorem sum_le {α : Type} [DecidableEq α] (f : α → Rat) (nonneg : ∀ x,0 ≤ f x)
    {xs : List α} (nd : xs.Nodup) (ys : List α) (cov : ∀ x ∈ xs, x ∈ ys) : sumBy f xs ≤ sumBy f ys := by
  induction xs generalizing ys with
  | nil =>
    change 0≤ sumBy f ys
    induction ys with
    | nil => exact Rat.le_refl
    | cons x u h =>
      apply Rat.add_nonneg (nonneg x)
      exact h (by simp)
  | cons x xs ih =>
    have fresh := List.nodup_cons.mp nd
    have xm := cov x (by simp)
    rw [mass_erase f x ys xm]
    apply Rat.add_le_add_left.mpr
    apply ih fresh.2
    intro q hq
    have ne : q≠x := by intro eq; exact fresh.1 (eq ▸ hq)
    exact (List.mem_erase_of_ne ne).mpr (cov q (List.mem_cons_of_mem _ hq))
private theorem finite_bound (xs : List Index) : ∃ n,∀ x∈xs, x.1<n ∧ x.2.1<n ∧ x.2.2<n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,bound⟩ := ih
    refine ⟨max n (max x.1 (max x.2.1 x.2.2))+1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · omega
    · have := bound y ht; omega
private theorem inv_pow' (a : Rat) (n : Nat) : a⁻¹^n=(a^n)⁻¹ := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ,ih,Rat.inv_mul_rev,Rat.mul_comm]
theorem cost_eq {w z p : Nat} {x : Index} (eq : p+1=val w z x) :
    WitegTerminalEuler.cost p = weight (1/(w:Rat)) (1/(z:Rat)) x := by
  simp only [WitegTerminalEuler.cost,eq,val,weight,Rat.natCast_mul,Rat.natCast_pow,
    Rat.natCast_ofNat,Rat.div_def,Rat.one_mul,inv_pow',Rat.pow_succ,Rat.inv_mul_rev]
  have cancel : (2:Rat)*2⁻¹=1 := by decide +kernel
  calc
    _ = ((2:Rat)*2⁻¹)*(((2:Rat)^x.1)⁻¹*((w:Rat)^x.2.1)⁻¹*((z:Rat)^x.2.2)⁻¹) := by ac_rfl
    _ = _ := by rw [cancel,Rat.one_mul]
theorem reciprocal {Z z : Nat} (lo : 1<Z) (order : Z≤z) :
    0 ≤ (1/(z:Rat)) ∧ 1/(z:Rat) ≤ 1/(Z:Rat) ∧ 1/(Z:Rat) < 1 := by
  have hz : (0:Rat)<z := Rat.natCast_pos.mpr (by omega)
  have hZ : (0:Rat)<Z := Rat.natCast_pos.mpr (by omega)
  refine ⟨by simpa only [Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr hz),?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right (c:=(z:Rat)*Z) _ (Rat.mul_pos hz hZ)
    have zh : (1/(z:Rat))*((z:Rat)*Z)=Z := by rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hz),Rat.one_mul]
    have Zh : (1/(Z:Rat))*((z:Rat)*Z)=z := by
      rw [Rat.mul_comm (z:Rat) Z,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hZ),Rat.one_mul]
    rw [zh,Zh]; exact Rat.natCast_le_natCast.mpr order
  · apply (Rat.mul_lt_mul_right hZ).mp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hZ),Rat.one_mul]
    exact Rat.natCast_lt_natCast.mpr lo
theorem weight_mono {r s t : Rat} (r0 : 0≤r) (s0 : 0≤ s) (st : s≤t) (x : Index) :
    weight r s x ≤ weight r t x := by
  have pow (n : Nat) : s^n ≤ t^n := by
    induction n with
    | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact mul_mono ih st s0 (Rat.pow_nonneg (Rat.le_trans s0 st))
  exact Rat.mul_le_mul_of_nonneg_left (pow x.2.2)
    (Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel : (0:Rat)≤1/2)) (Rat.pow_nonneg r0))
private theorem assignment {w z Z K I : Nat} {donors : List Nat} (nd : donors.Nodup)
    (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x)
    (r0 : 0≤1/(w:Rat)) (z0 : 0≤1/(z:Rat)) (order : 1/(z:Rat)≤1/(Z:Rat)) :
    ∃ xs : List Index, xs.Nodup ∧ xs.map (val w z)=donors.map Nat.succ ∧
      (∀x∈xs,omitted K I x) ∧ WitegTerminalEuler.mass donors ≤ sumBy (weight (1/(w:Rat)) (1/(Z:Rat))) xs := by
  induction donors with
  | nil => exact ⟨[],by simp,rfl,by simp,Rat.le_refl⟩
  | cons p ps ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨x,eq,om⟩ := choose p (by simp)
    obtain ⟨xs,distinctXs,ident,coverage,bound⟩ := ih distinct
      (fun q h => choose q (List.mem_cons_of_mem _ h))
    have unseen : x∉xs := by
      intro h
      have got : val w z x∈xs.map (val w z) := List.mem_map.mpr ⟨x,h,rfl⟩
      rw [ident,←eq] at got
      obtain ⟨q,hq,same⟩ := List.mem_map.mp got
      exact fresh (Nat.succ.inj same ▸ hq)
    refine ⟨x::xs,List.nodup_cons.mpr ⟨unseen,distinctXs⟩,?_,?_,?_⟩
    · simp only [List.map_cons,ident,←eq,Nat.succ_eq_add_one]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact om
      · exact coverage y h
    · apply add_mono _ bound
      rw [cost_eq eq]
      exact weight_mono r0 z0 order x
theorem hidden_mass {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z) (order : Z≤z)
    (nd : donors.Nodup) (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x) :
    WitegTerminalEuler.mass donors ≤ budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  obtain ⟨r0,_,r1⟩ := reciprocal hw (Nat.le_refl w)
  obtain ⟨z0,st,s1⟩ := reciprocal hZ order
  have s0 := Rat.le_trans z0 st
  obtain ⟨xs,distinct,_,out,bound⟩ := assignment nd choose r0 z0 st
  obtain ⟨n,extent⟩ := finite_bound xs
  exact Rat.le_trans bound (Rat.le_trans (sum_le _ (weight_pos r0 s0) distinct (boxes K I n)
    (fun x h => covers (extent x h) (out x h))) (boxes_le r0 r1 s0 s1 K I n))
theorem hidden_mass_with_holes {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z)
    (order : Z≤z) (nd : donors.Nodup) (choose : ∀p∈donors,∃x, p+1=val w z x ∧ omitted K I x)
    (holes : List Index) (fresh : holes.Nodup) (outside : ∀x∈holes,omitted K I x)
    (absent : ∀x∈holes,val w z x∉donors.map Nat.succ) :
    WitegTerminalEuler.mass donors + sumBy (weight (1/(w:Rat)) (1/(Z:Rat))) holes ≤
      budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  obtain ⟨r0,_,r1⟩ := reciprocal hw (Nat.le_refl w)
  obtain ⟨z0,st,s1⟩ := reciprocal hZ order
  have s0 := Rat.le_trans z0 st
  obtain ⟨xs,distinct,ident,out,bound⟩ := assignment nd choose r0 z0 st
  have disj (x : Index) (hx : x∈xs) (y : Index) (hy : y∈holes) : x≠y := by
    rintro rfl
    apply absent x hy
    rw [←ident]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have all := List.nodup_append.mpr ⟨distinct,fresh,disj⟩
  obtain ⟨n,extent⟩ := finite_bound (xs++holes)
  have cover (x : Index) (h : x ∈ xs++holes) : x∈boxes K I n := by
    apply covers (extent x h)
    exact (List.mem_append.mp h).elim (out x) (outside x)
  have upper := sum_le _ (weight_pos r0 s0) all (boxes K I n) cover
  rw [sum_append] at upper
  exact Rat.le_trans (Rat.add_le_add_right.mpr bound) (Rat.le_trans upper (boxes_le r0 r1 s0 s1 K I n))
end WitegHiddenSum
end

section
namespace WitegOrdinaryTerminals
open WitegForest ConfigBudget WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices
theorem bounded_mem {w e k i p : Nat} (mode : Mode) (hk : 0<k) (hK : k≤kLimit (2^e))
    (hI : i≤ iLimit w (2^e)) (form : p+1=2^k*w^i)
    (permitted : WitegDonorFilter.permitted w p=true) : p∈(makeConfig w e mode).terminals := by
  change p∈(List.range (kLimit (2^e))).flatMap (fun t => (powers w (2^e)).filterMap fun wi =>
    let n := 2^(t+1)*wi-1
    if WitegDonorFilter.permitted w n then some n else none)
  apply List.mem_flatMap.mpr
  refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨w^i,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  simp only [show k-1+1=k by omega,←form,Nat.add_sub_cancel,permitted,↓reduceIte]
def possible (w e L : Nat) := (makeConfig w e .ordinary).terminals.filter (fun p => decide (L≤p))
def hidden (w e L : Nat) (stripped : Nat → Nat) (ps : List Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible w e L).contains p)
theorem mass {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    WitegTerminalEuler.mass (hidden w e (lowerAt s) stripped ps) ≤
    BudgetGeometric.budget (kLimit (2^e)) (iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) := by
  let c := makeConfig w e .ordinary
  have guards := (valid_iff w e .ordinary).mp ok
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  apply WitegHiddenSum.hidden_mass guards.1 guards.2.1 hz ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
  intro p h
  obtain ⟨hm,miss⟩ := List.mem_filter.mp h
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have zero : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible w e (lowerAt s) := by simpa using miss
  have cutoff : lowerAt s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have off : p∉c.terminals := fun member => notListed (List.mem_filter.mpr ⟨member,decide_eq_true cutoff⟩)
  obtain ⟨_,perm,k,i,j,hk,_,representation⟩ := live.ground p hp
  change p+1=2^k*(w^i*(z^j*stripped p)) at representation
  have form : p+1=2^k*(w^i*z^j) := by simpa only [zero,Nat.mul_one] using representation
  refine ⟨(k-1,i,j),?_,?_⟩
  · change p+1=2^(k-1+1)*(w^i*z^j)
    simpa only [show k-1+1=k by omega] using form
  · change 0<j ∨ iLimit w (2^e)< i ∨ kLimit (2^e)≤k-1
    by_cases hj : j=0
    · by_cases hi : i≤ iLimit w (2^e)
      · by_cases hK : k≤kLimit (2^e)
        · exact False.elim (off (bounded_mem .ordinary hk hK hi
            (by simpa only [hj,Nat.pow_zero,Nat.mul_one] using form) perm))
        · omega
      · omega
    · omega
private theorem catalog_product (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = product cap xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fraction.ratProduct,product,ih,Fraction.value_eq_div,ceiling,cap]
theorem endpoints {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
      Fraction.value (terminalCap (makeConfig w e .ordinary) (lowerAt s)) := by
  let c := makeConfig w e .ordinary
  have L2 : 2≤lowerAt s := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have vc (p) (h : p∈possible w e (lowerAt s)) : 1<p :=
    Nat.le_trans L2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mh := mass ok hz strict live
  have main := WitegTerminalEuler.endpoint_bound stripped ps (possible w e (lowerAt s)) w e .ordinary ok nd
    (fun p hp => live.sizes p (List.mem_append_right _ hp)) vc (by
      simpa only [hidden,BudgetGeometric.correctionValue,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using mh)
  have pos := corrected_budget w e .ordinary ok
  change _ ≤ Fraction.value (terminalCap c (lowerAt s))
  rw [(terminalCap_value c L2 pos.1).2,catalog_product,Rat.mul_comm]
  exact main
end WitegOrdinaryTerminals
end

section
namespace WitegCapacityIndex
abbrev Pair := Nat × Nat
def leastTag (d : Nat) (tags : List Nat) : Nat :=
  ((tags.filter (fun q => d % q == 0)).min?).getD 0
def charge (tags : List Nat) (v : Pair) : Option Pair :=
  if 1 < v.2 then some (v.1, leastTag v.2 tags) else none
def pays (tags : List Nat) (q d : Nat) : Bool :=
  decide (1 < d) && tags.contains q && decide (q ∣ d) &&
    tags.all (fun t => decide (t ∣ d → q ≤ t))
theorem pays_iff_least {q d : Nat} {tags : List Nat} (pos : 0 < q) :
    pays tags q d = true ↔ 1 < d ∧ q = leastTag d tags := by
  let ds := tags.filter (fun t => d % t == 0)
  have mem (t : Nat) : t ∈ ds ↔ t ∈ tags ∧ t ∣ d := by
    simp [ds, Nat.dvd_iff_mod_eq_zero]
  have iff : ds.min? = some q ↔ q ∈ tags ∧ q ∣ d ∧ ∀ t ∈ tags, t ∣ d → q ≤ t := by
    rw [List.min?_eq_some_iff, mem]
    constructor
    · rintro ⟨⟨hq,hd⟩,le⟩
      exact ⟨hq,hd,fun t ht div => le t ((mem _).mpr ⟨ht,div⟩)⟩
    · rintro ⟨hq,hd,le⟩
      exact ⟨⟨hq,hd⟩,fun t ht => le _ ((mem _).mp ht).1 ((mem _).mp ht).2⟩
  have op : ds.min? = some q ↔ q = ds.min?.getD 0 := by
    cases ds.min? with
    | none => simp [Nat.ne_of_gt pos]
    | some n => simp [eq_comm]
  change pays tags q d = true ↔ 1 < d ∧ q = ds.min?.getD 0
  rw [← op, iff]
  simp [pays, and_assoc, Decidable.imp_iff_not_or]
def fastFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  (xs.filterMap (charge tags)).foldl (fun acc (p,r) => if q == r then min acc p else acc) a
def referenceFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  ((xs.filter (fun v => pays tags q v.2)).map Prod.fst).foldr Nat.min a
private theorem le_fast (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ fastFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, 1 < v.2 → q = leastTag v.2 tags → b ≤ v.1 := by
  induction xs generalizing a with
  | nil => simp [fastFloor]
  | cons v xs ih =>
    rcases v with ⟨p,d⟩
    by_cases hd : 1 < d
    · by_cases same : q = leastTag d tags
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true,
          List.foldl_cons, same, beq_self_eq_true] at ⊢
        change (b ≤ fastFloor tags (leastTag d tags) (min a p) xs) ↔ _
        have eq := ih (min a p)
        rw [same] at eq
        rw [eq]
        simp [List.mem_cons, hd, and_assoc]
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true, List.foldl_cons,
          beq_eq_false_iff_ne.mpr same]
        change b ≤ fastFloor tags q a xs ↔ _
        rw [ih]
        simp [same, List.mem_cons]
    · simp only [fastFloor, List.filterMap_cons, charge, hd, if_false]
      change b ≤ fastFloor tags q a xs ↔ _
      rw [ih]
      simp [hd, List.mem_cons]
private theorem le_reference (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ referenceFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, pays tags q v.2 = true → b ≤ v.1 := by
  induction xs with
  | nil => simp [referenceFloor]
  | cons v xs ih =>
    by_cases h : pays tags q v.2 = true
    · simp only [referenceFloor, List.filter_cons, h, if_true, List.map_cons, List.foldr_cons]
      change b ≤ min v.1 (referenceFloor tags q a xs) ↔ _
      rw [Nat.le_min, ih]
      simp [List.mem_cons, h, and_left_comm]
    · simp only [referenceFloor, List.filter_cons, h]
      change b ≤ referenceFloor tags q a xs ↔ _
      rw [ih]
      simp [List.mem_cons, h]
theorem fast_eq_reference {tags : List Nat} {q a : Nat} {xs : List Pair} (pos : 0 < q) :
    fastFloor tags q a xs = referenceFloor tags q a xs := by
  have bounds (b : Nat) : b ≤ fastFloor tags q a xs ↔ b ≤ referenceFloor tags q a xs := by
    rw [le_fast,le_reference]
    simp only [pays_iff_least pos, and_imp]
  exact Nat.le_antisymm ((bounds _).mp (Nat.le_refl _)) ((bounds _).mpr (Nat.le_refl _))
end WitegCapacityIndex
end

section
namespace WitegForest
private theorem future_eq (c : Config) (L : Nat) (tags : List Nat) :
    ((List.range 6).flatMap (fun j => candidates c (L * 2^j) tags)) =
      WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w) := by
  have starts : (List.range 6).map (fun j => L * 2^j) = WitegSixSlabFloor.slabStarts L := by
    change [L*1,L*2,L*4,L*8,L*16,L*32] = [L,2*L,4*L,8*L,16*L,32*L]
    simp [Nat.mul_comm]
  unfold WitegSixSlabFloor.sixCandidates
  rw [← starts, List.flatMap_map]
  rfl
theorem capacity_eq_proved_floors (c : Config) (L : Nat) (tags : List Nat)
    (positive : ∀ q ∈ tags, 0 < q) :
    capacity c L tags = Fraction.product (tags.map fun q =>
      ceiling (max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
        (WitegDonorFilter.permitted c.w) q))) := by
  unfold capacity
  rw [future_eq]
  apply congrArg Fraction.product
  apply List.map_congr_left
  intro q hq
  let future := WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w)
  let defaultFloor := WitegSixSlabFloor.cutoff L c.Z q
  change ceiling (max L (max (2*q-1) (WitegCapacityIndex.fastFloor tags q defaultFloor future))) =
    ceiling (max (max L (2*q-1)) (WitegCapacityIndex.referenceFloor tags q defaultFloor future))
  rw [WitegCapacityIndex.fast_eq_reference (positive q hq), Nat.max_assoc]
end WitegForest
end

section
namespace WitegForest
open WitegSixSlabFloor WitegRefinedPrices WitegTagCancellation
private theorem product_map (xs : List Nat) (f : Nat → Fraction) (g : Nat → Rat)
    (eq : ∀ q ∈ xs, Fraction.value (f q) = g q) :
    Fraction.ratProduct (xs.map f) = product g xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons, Fraction.ratProduct, product, eq q (by simp),
      ih (fun t ht => eq t (List.mem_cons_of_mem _ ht))]
theorem capacity_value (c : Config) {tags : List Nat} {L : Nat} (hL : 2 ≤ L)
    (positive : ∀ q ∈ tags, 0 < q) :
    Fraction.value (capacity c L tags) = product (cost tags (fun q =>
      max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q))) tags := by
  let f := fun q => max (max L (2*q-1)) (tagFloor L c.Z c.w tags (WitegDonorFilter.permitted c.w) q)
  have flo (q : Nat) : 2 ≤ f q :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  rw [capacity_eq_proved_floors c L tags positive]
  change Fraction.value (Fraction.product (tags.map fun q => ceiling (f q))) = product (cost tags f) tags
  rw [Fraction.value_product]
  · apply product_map
    intro q hq
    simp only [cost, if_pos hq, Nat.max_eq_right (flo q), Fraction.value_eq_div, ceiling, cap]
  · intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    change 0 < f q - 1
    have := flo q
    omega
end WitegForest
end

section
namespace WitegForest
open WitegRefinedPrices WitegTagCancellation
theorem pending_le_capacity (c : Config) (stripped : Nat → Nat) {tags pending : List Nat}
    {L z : Nat} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ c.w)
    (distinct : (tags ++ pending).Nodup) (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map stripped).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (c.w^i * (z^j * stripped p)) % 2 = 1 ∧
        p+1 = 2^k * (c.w^i * (z^j * stripped p)) ∧ (0 < j → min L c.Z ≤ z)) :
    product (fun p => ratio (max 2 p)) pending ≤ Fraction.value (capacity c L tags) *
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) pending := by
  rw [capacity_value c hL (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (sizes q (List.mem_append_left _ hq)))]
  exact WitegAllocatedMass.residual_abundance stripped hL evenL hw distinct sizes prime ledger ground
end WitegForest
end

section
namespace WitegBalance
open WitegForest
private theorem donor_products (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) :
    0 < ps.prod ∧ ps.prod ≤ (ps.map Nat.succ).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨positive,le⟩ := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    exact ⟨Nat.mul_pos (pos p (by simp)) positive, Nat.mul_le_mul (Nat.le_succ p) le⟩
theorem below_target {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (ha : 0 < a) :
    r.lt (⟨a,b⟩ : Fraction) = true := by
  have t : Fraction.Represents (⟨a,b⟩ : Fraction) a b :=
    ⟨h.targetDenominator,h.targetDenominator,rfl⟩
  apply (Fraction.lt_iff h.ratio t).mpr
  obtain ⟨positive,le⟩ := donor_products pending h.positive
  have order := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right strict positive) (Nat.mul_le_mul_left m le)
  calc
    _ = a*(d*pending.prod)*b := by ac_rfl
    _ < a*(m*(pending.map Nat.succ).prod)*b :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left order ha) h.targetDenominator
    _ = _ := by ac_rfl
theorem kernel_strict {u v w : Nat} (hv : 0 < v) (hw : 0 < w) :
    u*v*w < (u+1)*(v+1)*(w+1) := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self u) hv) hw
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul (Nat.mul_le_mul_left (u+1) (Nat.le_succ v)) (Nat.le_succ w))
end WitegBalance
end

section
namespace WitegForest
theorem factor_value (n : Nat) : Fraction.value (factor n) = ((n+1 : Nat) : Rat) / n := by
  exact Fraction.value_eq_div _
theorem target_value : Fraction.value target = (4196191 : Rat) / 4194304 := by
  exact Fraction.value_eq_div _
theorem base_value (w zExp : Nat) (mode : Mode) (hw : 0 < w) :
    Fraction.value (makeConfig w zExp mode).base =
      Fraction.value (factor (2^128)) * Fraction.value (factor (w^32)) *
        Fraction.value (factor ((2^zExp)^2)) := by
  change Fraction.value (Fraction.product [factor (2^128),factor (w^32),factor ((2^zExp)^2)]) = _
  rw [Fraction.value_product]
  · simp only [Fraction.ratProduct,Rat.mul_one,Rat.mul_assoc]
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.two_pow_pos 128
    · exact Nat.pow_pos hw
    · exact Nat.pow_pos (Nat.two_pow_pos _)
end WitegForest
end

section
namespace WitegForest
open Fraction
private theorem nonnegative (x : Fraction) : 0 ≤ value x := by
  unfold value
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
theorem factor_antitone {a b : Nat} (pa : 0 < a) (ord : a ≤ b) :
    value (factor b) ≤ value (factor a) := by
  apply Rat.not_lt.mp
  intro bad
  have lib := (value_lt (x:=factor a) (y:=factor b) pa (Nat.lt_of_lt_of_le pa ord)).mpr bad
  change decide ((a+1)*b < (b+1)*a) = true at lib
  simp only [decide_eq_true_eq,Nat.add_mul,Nat.one_mul,Nat.mul_comm b a] at lib
  omega
private theorem product_mono {a b A B : Rat} (l : a ≤ A) (r : b ≤ B) (b0 : 0 ≤ b) (A0 : 0 ≤ A) :
    a*b ≤ A*B :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right l b0) (Rat.mul_le_mul_of_nonneg_left r A0)
theorem actual_repeated_le_base {w z e a f g : Nat} (mode : Mode)
    (hw : 0<w) (hz : 2^e ≤ z) (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    let u := 2^a
    let v := w^f
    let t := z^g
    value (⟨(u+1)*(v+1)*(t+1),u*v*t⟩ : Fraction) ≤ value (makeConfig w e mode).base := by
  have z0 := Nat.two_pow_pos e
  have x := factor_antitone (Nat.two_pow_pos 128) (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have y := factor_antitone (Nat.pow_pos hw) (Nat.pow_le_pow_right hw hf)
  have zz : (2^e)^2 ≤ z^g := Nat.le_trans (Nat.pow_le_pow_left hz 2)
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le z0 hz) hg)
  have t := factor_antitone (Nat.pow_pos z0) zz
  have xy := product_mono x y (nonnegative _) (nonnegative _)
  have xyz := product_mono xy t (nonnegative _)
    (Rat.mul_nonneg (nonnegative _) (nonnegative _))
  rw [base_value _ _ _ hw]
  simpa only [factor,value,Rat.mkRat_mul_mkRat,Int.natCast_mul] using xyz
end WitegForest
end

section
namespace WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
theorem base_pos (w e : Nat) (mode : Mode) (hw : 0<w) : 0<(makeConfig w e mode).base.den := by
  change 0<(Fraction.product [factor (2^128),factor (w^32),factor ((2^e)^2)]).den
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.two_pow_pos _
  · exact Nat.pow_pos hw
  · exact Nat.pow_pos (Nat.two_pow_pos _)
theorem capacity_pos (c : Config) (L : Nat) (tags : List Nat) (hL : 2≤L)
    (ht : ∀q∈tags,0<q) : 0<(capacity c L tags).den := by
  rw [capacity_eq_proved_floors c L tags ht]
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  change 0< max (max L (2*q-1)) _ - 1
  have bound : 2 ≤ max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
      (WitegDonorFilter.permitted c.w) q) :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  omega
end WitegDispatchPos
end

section
namespace WitegDispatchSound
open WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
theorem upper (mode : Mode) {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e mode).valid=true) (hz : 2^e≤z) (strict : d< m)
    (live : Live (makeConfig w e mode) z m d stripped s ps)
    (ep : product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤ Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s)))
    (repeated : mkRat m d ≤ Fraction.value (makeConfig w e mode).base) :
    let c := makeConfig w e mode
    let L := lowerAt s
    (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target = false := by
  let c := makeConfig w e mode
  let L := lowerAt s
  let R := Fraction.value s.ratio
  let T := Fraction.value (terminalCap c L)
  let C := Fraction.value (capacity c L s.tags)
  let B := Fraction.value c.base
  let mult := mkRat m d
  let factors := [s.ratio,c.base,terminalCap c L,capacity c L s.tags]
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have hL : 2≤L := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have cut (q) (hq : q∈ps) : L≤q := WitegBalanceJump.covers live.balance strict (by decide) (fun q hq => (live.ground q hq).1) q hq
  have evenL : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have tagpos (q) (hq : q∈s.tags) := (live.resources q (List.mem_append_left _ hq)).1
  have pos (x) (hx : x∈factors) : 0<x.den := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact live.balance.ratio.stored_pos
    · exact base_pos w e mode (by omega)
    · exact (terminalCap_value c hL (ConfigBudget.corrected_budget w e mode ok).1).1
    · exact capacity_pos c L s.tags hL tagpos
  have p := pending_le_capacity c stripped (z:=z) hL evenL hw live.pool live.sizes
    (fun q hq => (live.resources q hq).2) live.ledger (by
      intro q hq
      obtain ⟨_,perm,k,i,j,hk,odd,eq⟩ := live.ground q hq
      exact ⟨cut q hq,perm,k,i,j,hk,odd,eq,fun _ => Nat.le_trans (Nat.min_le_right ..) hz⟩)
  have ep_bound : product (fun p => ratio (max 2 p)) ps ≤ C*T :=
    Rat.le_trans p (Rat.mul_le_mul_of_nonneg_left ep (nonnegative _ _))
  have rb : R * product (fun p => ratio (max 2 p)) ps * mult = Fraction.value target :=
    exact_balance live.balance (fun p hp => live.sizes p (List.mem_append_right _ hp))
  have actual : Fraction.value target ≤ R*(B*(T*C)) := calc
    _ = R*product (fun p => ratio (max 2 p)) ps*mult := rb.symm
    _ ≤ R*(C*T)*mult := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left ep_bound (nonnegative _ _)) (nonnegative m d)
    _ ≤ R*(C*T)*B := Rat.mul_le_mul_of_nonneg_left repeated
      (Rat.mul_nonneg (nonnegative _ _) (Rat.mul_nonneg (nonnegative _ _) (nonnegative _ _)))
    _ = _ := by ac_rfl
  have price : Fraction.value (Fraction.product factors) = R*(B*(T*C)) := by
    rw [Fraction.value_product factors pos]
    simp only [factors,Fraction.ratProduct,Rat.mul_one,R,T,C,B]
  change (Fraction.product factors).lt target=false
  cases h : (Fraction.product factors).lt target with
  | false => rfl
  | true =>
    have lt := (Fraction.value_lt (Fraction.product_rep factors pos).stored_pos (by decide : 0<target.den)).mp h
    exact False.elim ((Rat.not_le.mpr lt) (price.symm ▸ actual))
end WitegDispatchSound
end

section
namespace WitegDispatchCases
open WitegTreeTraversal
def accepted {S : Type} (D : Decision S) (Q : S→Prop) : Prop :=
    match D with
    | .lower | .upper => False
    | .cutoff => True
    | .children cs => none ∈ cs ∨ ∃t,some t∈cs ∧ Q t
theorem preserves {S : Type} (D : Decision S) (Q : S→Prop)
    (states : D=.cutoff ∨ ∃cs, D=.children cs)
    (child : ∀cs, D=.children cs → ∃t,some t∈cs ∧ Q t) :
    accepted D Q := by
  cases D with
  | lower => rcases states with e | ⟨_,e⟩ <;> cases e
  | upper => rcases states with e | ⟨_,e⟩ <;> cases e
  | cutoff => trivial
  | children cs => exact Or.inr (child cs rfl)
theorem closed {S : Type} (f : S→Decision S) (Q : S→Prop)
    (leaf : ∀s,Q s→ f s=.cutoff ∨ ∃cs, f s=.children cs)
    (branch : ∀s,Q s→ ∀cs, f s=.children cs → ∃t,some t∈cs ∧ Q t)
    (depth : Nat) (start : S) (zero : (visit f depth start).unresolved=0) : ¬Q start :=
  WitegTreeTraversal.excludes f Q (fun s hs => preserves (f s) Q (leaf s hs) (branch s hs)) depth start zero
end WitegDispatchCases
end

section
namespace WitegDispatchClassify
open WitegForest WitegGenuineDispatch
theorem remaining (c : Config) (s : State) (below : s.ratio.lt target = true)
    (top : (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false) :
    dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
  unfold dispatch
  rw [below]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [top]
  simp only [Bool.false_eq_true,↓reduceIte]
  by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
  · rw [if_pos hit]
    exact Or.inl rfl
  · rw [if_neg hit]
    exact Or.inr ⟨_,rfl⟩
end WitegDispatchClassify
end

section
namespace WitegVisitSound
open WitegForest WitegGenuineDispatch
theorem excludes (c : Config) {z m d : Nat} (stripped : Nat→Nat)
    (strict : d< m) (hw : 2≤c.w) (hz : c.Z≤z) (residue : c.residue=true → z%3=2)
    (top : ∀s ps, Live c z m d stripped s ps →
      (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false)
    (depth : Nat) (start : State) (zero : (visit c depth start).unresolved=0) :
    ¬∃ps,Live c z m d stripped start ps := by
  let P : State→Prop := fun s => ∃ps,Live c z m d stripped s ps
  have remaining (s : State) (h : P s) : dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
    obtain ⟨ps,live⟩ := h
    have below : s.ratio.lt target=true := WitegBalance.below_target live.balance strict (by decide)
    exact WitegDispatchClassify.remaining c s below (top s ps live)
  have child (s : State) (h : P s) (cs) (eq : dispatch c s=.children cs) :
      ∃t,some t∈cs ∧ P t := by
    obtain ⟨ps,live⟩ := h
    obtain ⟨t,ht,_,_,next⟩ := child_exists live strict hw hz residue eq
    exact ⟨t,ht,_,next⟩
  exact WitegDispatchCases.closed (dispatch c) P remaining child depth start zero
end WitegVisitSound
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch
def rootState : State := ⟨2048,[31,223,607],Fraction.one⟩
theorem valid_and_zero (w e : Nat) (mode : Mode) (closed : (searchMode w e mode).unresolved=0) :
    let c := makeConfig w e mode
    c.valid=true ∧ (visit c (e+2) rootState).unresolved=0 := by
  let c := makeConfig w e mode
  change c.valid=true ∧ (visit c (e+2) rootState).unresolved=0
  change (if c.valid then visit c (e+2) rootState else {unresolved:=1}).unresolved=0 at closed
  cases h : c.valid with
  | true =>
    rw [if_pos h] at closed
    exact ⟨rfl,closed⟩
  | false =>
    rw [if_neg (by rw [h]; decide)] at closed
    contradiction
end WitegDispatchElimination
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch WitegTagCancellation WitegRefinedPrices
theorem excludes (mode : Mode) {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e mode).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g)
    (residue : (makeConfig w e mode).residue=true → z%3=2)
    (endpoints : ∀{m d s ps}, (makeConfig w e mode).valid=true → d< m →
      Live (makeConfig w e mode) z m d stripped s ps →
      product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
        Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s))) :
    ¬∃ps, Live (makeConfig w e mode) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps := by
  let c := makeConfig w e mode
  let m := (2^a+1)*(w^f+1)*(z^g+1)
  let d := 2^a*w^f*z^g
  obtain ⟨ok,zero⟩ := valid_and_zero w e mode closed
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have strict (u v t : Nat) : u*v*t < (u+1)*(v+1)*(t+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)))
  have dm : d< m := strict _ _ _
  have rep := actual_repeated_le_base mode (by omega : 0<w) hz ha hf hg
  exact WitegVisitSound.excludes c stripped dm hw hz residue
    (fun _ _ live => WitegDispatchSound.upper mode ok hz dm live (endpoints ok dm live) rep) (e+2) rootState zero
theorem ordinary {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e .ordinary).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g) :
    ¬∃ps, Live (makeConfig w e .ordinary) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .ordinary closed hz ha hf hg (by intro h; contradiction)
    (fun ok strict live => WitegOrdinaryTerminals.endpoints ok hz strict live)
end WitegDispatchElimination
end

section
namespace WitegHiddenSixHoles
open WitegHiddenGeometric WitegHiddenBoxes WitegHiddenSum WitegForest.BudgetGeometric
def holes : List Index := [(0,0,1),(2,0,1),(4,0,1),(6,0,1),(8,0,1),(10,0,1)]
private theorem facts {x : Index} (mem : x∈holes) : 2^(x.1+1)%3=2 ∧ x.2.1=0 ∧ x.2.2=1 := by
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem holes_weight (r s : Rat) : sumBy (weight r s) holes=(1365/1024:Rat)*s := by
  let coefficient := fun x : Index => (1/2:Rat)^x.1
  have align (xs : List Index) (valid : ∀x∈xs,x∈holes) :
      sumBy (weight r s) xs = sumBy coefficient xs * s := by
    induction xs with
    | nil => exact (Rat.zero_mul _).symm
    | cons x xs ih =>
      obtain ⟨_,hi,hj⟩ := facts (valid x (by simp))
      have rest (y : Index) (hy : y∈xs) := valid y (List.mem_cons_of_mem _ hy)
      simp only [sumBy,weight,hi,hj,Rat.pow_zero,Rat.pow_one,Rat.mul_one,ih rest,Rat.add_mul,coefficient]
  rw [align holes (fun _ h=>h)]
  exact congrArg (·*s) (show sumBy coefficient holes=(1365/1024:Rat) by decide +kernel)
theorem excludes_holes {w z : Nat} (residue : z%3=2) {donors : List Nat}
    (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    ∀x∈holes,val w z x∉donors.map Nat.succ := by
  intro x hx mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  obtain ⟨binary,hi,hj⟩ := facts hx
  have mod := congrArg (·%3) eq
  simp only [val,hi,hj,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_mod (2^(x.1+1)) z,
    binary,residue] at mod
  have dvd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have := prime p hp 3 dvd
  have := large p hp
  omega
theorem hidden_mass {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z) (order : Z≤z)
    (nd : donors.Nodup) (choose : ∀p∈donors,∃x,p+1=val w z x ∧ omitted K I x)
    (residue : z%3=2) (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    WitegTerminalEuler.mass donors ≤ budget K I (1/(w:Rat)) (1/(Z:Rat)) -
      correctionValue Z .sixHoles := by
  have out (x : Index) (hx : x∈holes) : omitted K I x := Or.inl (by rw [(facts hx).2.2]; decide)
  have res := hidden_mass_with_holes hw hZ order nd choose holes (by decide +kernel) out
    (excludes_holes residue prime large)
  rw [holes_weight] at res
  exact Rat.le_sub_iff.mpr res
end WitegHiddenSixHoles
end

section
namespace WitegSixHoleTerminals
open WitegForest ConfigBudget WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices
def possible (w e L : Nat) := (makeConfig w e .sixHoles).terminals.filter (fun p => decide (L≤p))
def hidden (w e L : Nat) (stripped : Nat → Nat) (ps : List Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible w e L).contains p)
theorem mass {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .sixHoles).valid=true) (hz : 2^e≤z) (residue : z%3=2) (strict : d< m)
    (live : Live (makeConfig w e .sixHoles) z m d stripped s ps) :
    WitegTerminalEuler.mass (hidden w e (lowerAt s) stripped ps) ≤
    BudgetGeometric.budget (kLimit (2^e)) (iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) -
      BudgetGeometric.correctionValue (2^e) .sixHoles := by
  let c := makeConfig w e .sixHoles
  have guards := (valid_iff w e .sixHoles).mp ok
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mem (p) (h : p∈hidden w e (lowerAt s) stripped ps) : p∈ps :=
    (List.mem_filter.mp (List.mem_filter.mp h).1).1
  apply WitegHiddenSixHoles.hidden_mass guards.1 guards.2.1 hz
    ((nd.sublist List.filter_sublist).sublist List.filter_sublist) _ residue
    (fun p hp => (live.resources p (List.mem_append_right _ (mem p hp))).2)
    (fun p hp => Nat.lt_of_lt_of_le live.large (live.ground p (mem p hp)).1)
  intro p h
  obtain ⟨hm,miss⟩ := List.mem_filter.mp h
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have zero : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible w e (lowerAt s) := by simpa using miss
  have cutoff : lowerAt s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have off : p∉c.terminals := fun member => notListed (List.mem_filter.mpr ⟨member,decide_eq_true cutoff⟩)
  obtain ⟨_,perm,k,i,j,hk,_,representation⟩ := live.ground p hp
  change p+1=2^k*(w^i*(z^j*stripped p)) at representation
  have form : p+1=2^k*(w^i*z^j) := by simpa only [zero,Nat.mul_one] using representation
  refine ⟨(k-1,i,j),?_,?_⟩
  · change p+1=2^(k-1+1)*(w^i*z^j)
    simpa only [show k-1+1=k by omega] using form
  · change 0<j ∨ iLimit w (2^e)< i ∨ kLimit (2^e)≤k-1
    by_cases hj : j=0
    · by_cases hi : i≤ iLimit w (2^e)
      · by_cases hK : k≤kLimit (2^e)
        · exact False.elim (off (WitegOrdinaryTerminals.bounded_mem .sixHoles hk hK hi
            (by simpa only [hj,Nat.pow_zero,Nat.mul_one] using form) perm))
        · omega
      · omega
    · omega
private theorem catalog_product (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = product cap xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fraction.ratProduct,product,ih,Fraction.value_eq_div,ceiling,cap]
theorem endpoints {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .sixHoles).valid=true) (hz : 2^e≤z) (residue : z%3=2) (strict : d< m)
    (live : Live (makeConfig w e .sixHoles) z m d stripped s ps) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
      Fraction.value (terminalCap (makeConfig w e .sixHoles) (lowerAt s)) := by
  let c := makeConfig w e .sixHoles
  have L2 : 2≤lowerAt s := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have vc (p) (h : p∈possible w e (lowerAt s)) : 1<p :=
    Nat.le_trans L2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mh := mass ok hz residue strict live
  have main := WitegTerminalEuler.endpoint_bound stripped ps (possible w e (lowerAt s)) w e .sixHoles ok nd
    (fun p hp => live.sizes p (List.mem_append_right _ hp)) vc (by
      simpa only [hidden] using mh)
  have pos := corrected_budget w e .sixHoles ok
  change _ ≤ Fraction.value (terminalCap c (lowerAt s))
  rw [(terminalCap_value c L2 pos.1).2,catalog_product,Rat.mul_comm]
  exact main
end WitegSixHoleTerminals
end

section
namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch
theorem sixHoles {w e z a f g : Nat} {stripped : Nat → Nat}
    (closed : (searchMode w e .sixHoles).unresolved = 0)
    (hz : 2^e ≤ z) (residue : z % 3 = 2)
    (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    ¬ ∃ ps, Live (makeConfig w e .sixHoles) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .sixHoles closed hz ha hf hg (fun _ => residue)
    (fun ok strict live => WitegSixHoleTerminals.endpoints ok hz residue strict live)
end WitegDispatchElimination
end

section
namespace WitegTrialPrime
def trialFactors : List Nat := (List.range 158).map Nat.succ
private theorem mem_factors {d : Nat} : d ∈ trialFactors ↔ 0 < d ∧ d ≤ 158 := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨pos,bound⟩
    exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),by omega⟩
private theorem product_eq : trialFactors.prod = WitegMaskTables.trial := by decide +kernel
private theorem member_divides {d : Nat} {xs : List Nat} (h : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _
private theorem coprime_product (q : Nat) (xs : List Nat) (h : ∀ x ∈ xs, q.Coprime x) :
    q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.gcd_one_right q
  | cons x xs ih => exact (h x (by simp)).mul_right (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
theorem gcd_iff_prime_def {q : Nat} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.gcd WitegMaskTables.trial = 1 ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1 := by
  constructor
  · intro ok
    refine ⟨by omega,?_⟩
    intro m less divides
    by_cases one : m = 1
    · exact one
    obtain ⟨n,eq⟩ := divides
    have mp : 2 ≤ m := by
      by_cases h : m=0
      · simp [h] at eq; omega
      · omega
    have np : 2 ≤ n := by
      by_cases h : n=0
      · simp [h] at eq; omega
      · by_cases j : n=1
        · simp [j] at eq; omega
        · omega
    have witness : ∃ d, 2≤d ∧ d≤158 ∧ d∣q := by
      by_cases h : m≤158
      · exact ⟨m,mp,h,⟨n,eq⟩⟩
      · have short : n≤158 := by
          by_cases h' : n≤158
          · exact h'
          · have wide := Nat.mul_le_mul (by omega : 159≤ m) (by omega : 159≤n)
            omega
        exact ⟨n,np,short,⟨m,by rw [eq,Nat.mul_comm]⟩⟩
    obtain ⟨d,hd,top,dq⟩ := witness
    have dtrial : d∣WitegMaskTables.trial := product_eq ▸ member_divides (mem_factors.mpr ⟨by omega,top⟩)
    have both := Nat.dvd_gcd dq dtrial
    rw [ok] at both
    have := Nat.le_of_dvd (by decide : 0<1) both
    omega
  · rintro ⟨_,prime⟩
    rw [← product_eq]
    apply coprime_product
    intro x hx
    obtain ⟨pos,short⟩ := mem_factors.mp hx
    have small := Nat.le_of_dvd pos (Nat.gcd_dvd_right q x)
    exact prime _ (by omega) (Nat.gcd_dvd_left q x)
end WitegTrialPrime
end

section
namespace WitegBoundedPrimeRank
theorem rank_eq {prime : Nat → Prop} [DecidablePred prime]
    (spec : ∀ q : Nat, prime q ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1)
    {w : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989) (mod4 : w%4 = 1) (hp : prime w) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q))) = WitegMaskTables.kept w := by
  have equiv (q : Nat) (high : q ≤ 24989) :
      WitegMaskTables.eligible q = true ↔ 2626 ≤ q ∧ q%4=1 ∧ prime q := by
    simp only [WitegMaskTables.eligible,decide_eq_true_eq]
    constructor
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(spec q).mpr ((WitegTrialPrime.gcd_iff_prime_def low high).mp good)⟩
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(WitegTrialPrime.gcd_iff_prime_def low high).mpr ((spec q).mp good)⟩
  have counts : (List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q)) =
      WitegRankScan.rank WitegMaskTables.eligible w := by
    apply List.countP_congr
    intro q hq
    have below := List.mem_range.mp hq
    simpa only [decide_eq_true_eq] using (equiv q (by omega)).symm
  rw [counts]
  exact WitegMaskTables.mask_eq_kept hi ((equiv w hi).mpr ⟨lo,mod4,hp⟩)
theorem residue_of_height {w s : Nat} (lo : 1 ≤ w) (hs : 1 ≤ s) (h : 2^(s+1) ∣ w-1) :
    w % 4 = 1 := by
  have pow : 4 ∣ 2^(s+1) := Nat.pow_dvd_pow 2 (by omega : 2≤ s+1)
  have mod := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans pow h)
  omega
end WitegBoundedPrimeRank
end

section
namespace WitegPrimeMask
theorem prime_iff_gcd {q : ℕ} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.Prime ↔ Nat.gcd q WitegMaskTables.trial = 1 :=
  Nat.prime_def_lt.trans (WitegTrialPrime.gcd_iff_prime_def lo hi).symm
theorem registered_rank {w : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (residue : w % 4 = 1) (hp : w.Prime) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  WitegBoundedPrimeRank.rank_eq (prime := Nat.Prime) (fun _ => Nat.prime_def_lt) lo hi residue hp
theorem at_registered_height {w s : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  registered_rank lo hi (WitegBoundedPrimeRank.residue_of_height (by omega) hs hd) hp
end WitegPrimeMask
end

section
namespace WitegSurvivorHeight
open WitegMaskTables
private theorem check512 : (List.range 49).all (fun k =>
    let w := 512*k+1
    !eligible w || !kept w || decide
      (w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361)) = true := by
  decide +kernel
theorem surviving_height {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) := by
  by_cases h8 : 8 ≤ s
  · have hd512 : 512 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 9≤ s+1)) hd
    obtain ⟨k,hk⟩ := hd512
    have eqw : w = 512*k+1 := by omega
    have eligiblew : eligible w = true := decide_eq_true ⟨lo,
      WitegBoundedPrimeRank.residue_of_height (by omega) hs hd,
      (WitegPrimeMask.prime_iff_gcd lo hi).mp hp⟩
    have pass := List.all_eq_true.mp check512 k (List.mem_range.mpr (by omega))
    dsimp only at pass
    rw [← eqw, eligiblew, survives] at pass
    have candidates : w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361 := of_decide_eq_true pass
    have bad (h10 : 10 ≤ s) : False := by
      have h2048 : 2048 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 11≤ s+1)) hd
      rcases candidates with h|h|h|h <;> rw [h] at h2048 <;> revert h2048 <;> decide +kernel
    refine ⟨Nat.le_of_not_gt bad, fun _ => ?_, fun h9 => ?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using candidates
    · have h1024 : 1024 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 10≤ s+1)) hd
      rcases candidates with h|h|h|h
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 7681-1) h1024)
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 11777-1) h1024)
      · exact Or.inl h
      · exact Or.inr h
  · exact ⟨by omega, fun h => (h8 h).elim, fun h => (h8 (by omega)).elim⟩
theorem registered_survivor {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime))) = true ∧
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) :=
  ⟨(WitegPrimeMask.at_registered_height lo hi hp hs hd).trans survives,
    surviving_height lo hi hp hs hd survives⟩
end WitegSurvivorHeight
end

section
namespace WitegRegisteredH3Candidate
open WitegForest WitegGenuineDispatch WitegDispatchElimination
def RejectedSearches : Prop :=
  ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
    WitegMaskTables.kept w = false →
    ∃ e : ℕ, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0)
theorem registered_of_rejected_searches (closed : RejectedSearches) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro n w z s inputs lo large residue binary multiple height divisor
  obtain ⟨unit,rep,wlo,whi,zlo,forced,small⟩ := inputs
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  cases keptEq : WitegMaskTables.kept w with
  | true =>
    exact WitegSurvivorHeight.registered_survivor lo whi wp height divisor keptEq
  | false =>
    exfalso
    obtain ⟨e,he,search⟩ := closed w lo whi wp
      (WitegBoundedPrimeRank.residue_of_height (by omega) height divisor) keptEq
    have floor : 2^e ≤ z := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans large
    have hn : n≠0 := unit.2.ne'
    obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
    have powerw : 2≤n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
    have exponentW : 32≤n.factorization w := Nat.le_of_dvd (by omega) multiple
    have exponentZ : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
    have exponent2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    let stripped := fun p => OrdinaryProduct.strip w z (p+1)
    have root (mode : Mode) :
        ∃ ps, Live (makeConfig w e mode) z
          ((2^n.factorization 2+1)*(w^n.factorization w+1)*(z^n.factorization z+1))
          (2^n.factorization 2*w^n.factorization w*z^n.factorization z) stripped rootState ps :=
      ⟨WitegRegisteredStart.pending n w z,
        WitegRegisteredLive.initial (makeConfig w e mode) rfl unit rep wlo whi zlo forced small binary⟩
    rcases search with ordinary | holes
    · exact WitegDispatchElimination.ordinary (stripped:=stripped) ordinary floor
        exponent2 exponentW exponentZ (root .ordinary)
    · exact WitegDispatchElimination.sixHoles (stripped:=stripped) holes floor residue
        exponent2 exponentW exponentZ (root .sixHoles)
end WitegRegisteredH3Candidate
end

section
namespace WitegRejectedCover
theorem rejectedSearches_of_rows (closed : RowsClosed) :
    WitegRegisteredH3Candidate.RejectedSearches :=
  registered_premise_of_rows closed
theorem registered_of_rows (closed : RowsClosed) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=
  WitegRegisteredH3Candidate.registered_of_rejected_searches (rejectedSearches_of_rows closed)
end WitegRejectedCover
end

#print axioms WitegRegisteredStart.initial_state
#print axioms WitegRegisteredBalance.from_registered
#print axioms WitegRegisteredLive.initial
#print axioms WitegNumericInstructions.finish
#print axioms WitegRejectedCover.registered_of_rows
