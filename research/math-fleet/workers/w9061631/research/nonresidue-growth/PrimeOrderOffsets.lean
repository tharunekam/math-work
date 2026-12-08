import ScaledResidueGrowth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Eleven fixed offsets covering every nonidentity residue. Only prime-order
subgroups need to be checked, so the largest row uses two modular identities. -/
namespace Sierpinski.ScaledGrowth
open OffsetDivisors

private def Intercepts (m B : ℕ) : Prop :=
  ∀ k : ℕ, k.Prime → k∣m-1 → ∃ a b w : ℕ,
    a∣B ∧ b∣B ∧ (w : ZMod m)^k=1 ∧ (a : ZMod m)*(w : ZMod m)+(b : ZMod m)=0

private theorem prime_in_product {k : ℕ} (hk : k.Prime) (L : List ℕ)
    (hL : ∀ r∈L, r.Prime) (h : k∣L.prod) : k∈L := by
  induction L with
  | nil =>
    have eq := Nat.eq_one_of_dvd_one (by simpa using h)
    exact False.elim (hk.ne_one eq)
  | cons a tail ih =>
    rcases hk.dvd_mul.mp (show k∣a*tail.prod from h) with ha | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hk (hL a (by simp))).mp ha))
    · exact List.mem_cons_of_mem a (ih (fun r hr => hL r (List.mem_cons_of_mem a hr)) ht)

private theorem nonidentity_grows {m B : ℕ} [Fact m.Prime] (hit : Intercepts m B)
    (q : ℕ) (hq : q%m≠1) : PowerOpposite m B q := by
  let y : ZMod m := q
  by_cases hy0 : y=0
  · exact ⟨1,1,1,1,one_dvd _,one_dvd _,by change ((1 : ℕ) : ZMod m)*y^1+((1 : ℕ) : ZMod m)*y^1=0; simp [hy0]⟩
  have prime : m.Prime := Fact.out
  have hy1 : y≠1 := by
    intro he
    apply hq
    have cast : (q : ZMod m)=(1 : ℕ) := by simpa [y] using he
    simpa only [Nat.mod_eq_of_lt prime.one_lt] using (ZMod.natCast_eq_natCast_iff' q 1 m).mp cast
  have hdiv := ZMod.orderOf_dvd_card_sub_one hy0
  have hpositive : 0<m-1 := by have h := prime.one_lt; omega
  have ho0 : orderOf y≠0 := by
    intro h
    rw [h] at hdiv
    have hz : m-1=0 := by simpa using hdiv
    omega
  have ho1 : orderOf y≠1 := fun h => hy1 (orderOf_eq_one_iff.mp h)
  obtain ⟨k,hk,hko⟩ := Nat.exists_prime_and_dvd ho1
  letI : NeZero k := ⟨hk.ne_zero⟩
  obtain ⟨a,b,w,ha,hb,hw,hab⟩ := hit k hk (hko.trans hdiv)
  have primitive : IsPrimitiveRoot (y^(orderOf y/k)) k :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div ho0 hko)
  obtain ⟨i,_,hi⟩ := primitive.eq_pow_of_pow_eq_one hw
  refine ⟨a,b,(orderOf y/k)*i,0,ha,hb,?_⟩
  change (a : ZMod m)*y^((orderOf y/k)*i)+(b : ZMod m)*y^0=0
  rw [pow_mul,hi,pow_zero,mul_one]
  exact hab

private theorem seed_lower {m B : ℕ} [NeZero m] (D : Finset ℕ)
    (hs : ∀ a∈D, a∣B) : (D.image (fun a => (a : ZMod m))).card≤(residues m B).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact mem_residues.mpr ⟨a,hs a ha,rfl⟩

set_option maxRecDepth 100000

private theorem intercepts_29 : Intercepts 29 6 := by
  intro k hk hd
  have hm : k∈([2,2,7] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,28,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,1,28,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,6,23,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_29 : 4≤(residues 29 6).card := by
  let D : Finset ℕ := {1,2,3,6}
  have size : (D.image (fun a => (a : ZMod 29))).card=4 := by decide +kernel
  simpa only [size] using seed_lower (m:=29) (B:=6) D (by decide +kernel)

private theorem intercepts_59 : Intercepts 59 12 := by
  intro k hk hd
  have hm : k∈([2,29] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨1,1,58,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,2,57,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_59 : 6≤(residues 59 12).card := by
  let D : Finset ℕ := {1,2,3,4,6,12}
  have size : (D.image (fun a => (a : ZMod 59))).card=6 := by decide +kernel
  simpa only [size] using seed_lower (m:=59) (B:=12) D (by decide +kernel)

private theorem intercepts_179 : Intercepts 179 36 := by
  intro k hk hd
  have hm : k∈([2,89] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨1,1,178,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,2,177,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_179 : 9≤(residues 179 36).card := by
  let D : Finset ℕ := {1,2,3,4,6,9,12,18,36}
  have size : (D.image (fun a => (a : ZMod 179))).card=9 := by decide +kernel
  simpa only [size] using seed_lower (m:=179) (B:=36) D (by decide +kernel)

private theorem intercepts_389 : Intercepts 389 78 := by
  intro k hk hd
  have hm : k∈([2,2,97] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,388,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,1,388,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨2,3,193,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_389 : 8≤(residues 389 78).card := by
  let D : Finset ℕ := {1,2,3,6,13,26,39,78}
  have size : (D.image (fun a => (a : ZMod 389))).card=8 := by decide +kernel
  simpa only [size] using seed_lower (m:=389) (B:=78) D (by decide +kernel)

private theorem intercepts_419 : Intercepts 419 84 := by
  intro k hk hd
  have hm : k∈([2,11,19] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,418,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨6,7,348,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨2,3,208,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_419 : 12≤(residues 419 84).card := by
  let D : Finset ℕ := {1,2,3,4,6,7,12,14,21,28,42,84}
  have size : (D.image (fun a => (a : ZMod 419))).card=12 := by decide +kernel
  simpa only [size] using seed_lower (m:=419) (B:=84) D (by decide +kernel)

private theorem intercepts_509 : Intercepts 509 102 := by
  intro k hk hd
  have hm : k∈([2,2,127] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,508,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,1,508,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,6,503,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_509 : 8≤(residues 509 102).card := by
  let D : Finset ℕ := {1,2,3,6,17,34,51,102}
  have size : (D.image (fun a => (a : ZMod 509))).card=8 := by decide +kernel
  simpa only [size] using seed_lower (m:=509) (B:=102) D (by decide +kernel)

private theorem intercepts_1019 : Intercepts 1019 204 := by
  intro k hk hd
  have hm : k∈([2,509] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨1,1,1018,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,2,1017,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_1019 : 12≤(residues 1019 204).card := by
  let D : Finset ℕ := {1,2,3,4,6,12,17,34,51,68,102,204}
  have size : (D.image (fun a => (a : ZMod 1019))).card=12 := by decide +kernel
  simpa only [size] using seed_lower (m:=1019) (B:=204) D (by decide +kernel)

private theorem intercepts_1259 : Intercepts 1259 252 := by
  intro k hk hd
  have hm : k∈([2,17,37] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,1258,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨6,7,1048,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,18,1241,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_1259 : 18≤(residues 1259 252).card := by
  let D : Finset ℕ := {1,2,3,4,6,7,9,12,14,18,21,28,36,42,63,84,126,252}
  have size : (D.image (fun a => (a : ZMod 1259))).card=18 := by decide +kernel
  simpa only [size] using seed_lower (m:=1259) (B:=252) D (by decide +kernel)

private theorem intercepts_10709 : Intercepts 10709 2142 := by
  intro k hk hd
  have hm : k∈([2,2,2677] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1,1,10708,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,1,10708,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,9,10700,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_10709 : 24≤(residues 10709 2142).card := by
  let D : Finset ℕ := {1,2,3,6,7,9,14,17,18,21,34,42,51,63,102,119,126,153,238,306,357,714,1071,2142}
  have size : (D.image (fun a => (a : ZMod 10709))).card=24 := by decide +kernel
  simpa only [size] using seed_lower (m:=10709) (B:=2142) D (by decide +kernel)

private theorem intercepts_21419 : Intercepts 21419 4284 := by
  intro k hk hd
  have hm : k∈([2,10709] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨1,1,21418,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,2,21417,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_21419 : 36≤(residues 21419 4284).card := by
  let D : Finset ℕ := {1,2,3,4,6,7,9,12,14,17,18,21,28,34,36,42,51,63,68,84,102,119,126,153,204,238,252,306,357,476,612,714,1071,1428,2142,4284}
  have size : (D.image (fun a => (a : ZMod 21419))).card=36 := by decide +kernel
  simpa only [size] using seed_lower (m:=21419) (B:=4284) D (by decide +kernel)

private theorem intercepts_39779 : Intercepts 39779 7956 := by
  intro k hk hd
  have hm : k∈([2,19889] : List ℕ) :=
    prime_in_product hk _ (by decide +kernel) (by simpa using hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨1,1,39778,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,2,39777,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem seed_39779 : 36≤(residues 39779 7956).card := by
  let D : Finset ℕ := {1,2,3,4,6,9,12,13,17,18,26,34,36,39,51,52,68,78,102,117,153,156,204,221,234,306,442,468,612,663,884,1326,1989,2652,3978,7956}
  have size : (D.image (fun a => (a : ZMod 39779))).card=36 := by decide +kernel
  simpa only [size] using seed_lower (m:=39779) (B:=7956) D (by decide +kernel)

/-- If every nonidentity prime class grows at a permitted offset and its
filtered prime factors exceed the half-residue bound, the original weighted
divisibility alternative holds with the unweighted choice. -/
private theorem registered {m B p : ℕ} [Fact m.Prime] (hit : Intercepts m B)
    (offset : 5*B=m+1) (period : m+1∣278460) (hbase : p%278460=1) (large : m≤2*p)
    (many : m<2*((residues m B).card+
      ((((p+m)/(m+1)).primeFactorsList).filter (fun q => q%m != 1)).length)) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  let n := (p+m)/(m+1)
  let L := n.primeFactorsList.filter (fun q => q%m != 1)
  have prime : m.Prime := Fact.out
  have mpos := prime.pos
  have hmod : p%(m+1)=1 := by
    rw [←Nat.mod_mod_of_dvd p period,hbase,Nat.mod_eq_of_lt (by omega : 1<m+1)]
  have d := Nat.mod_add_div p (m+1)
  rw [hmod] at d
  have he : p+m=(m+1)*(p/(m+1)+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have dv : m+1∣p+m := ⟨_,he⟩
  have eq : (m+1)*n=p+m := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel dv
  have hn : n≠0 := by intro h; rw [h,Nat.mul_zero] at eq; omega
  have div : L.prod∣n := by
    rw [←Nat.prod_primeFactorsList hn]
    exact List.Sublist.prod_dvd_prod List.filter_sublist
  have powers : ∀ q∈L, PowerOpposite m B q := by
    intro q hq
    exact nonidentity_grows hit q (by simpa only [bne_iff_ne] using (List.mem_filter.mp hq).2)
  obtain ⟨a,b,ha,hb,hm⟩ := scaled_opposite_of_factors L powers div many
  have identity : 5*(B*n)=p+m := by rw [←Nat.mul_assoc,offset,eq]
  have off : 5*(B*n)-p=m := by omega
  exact ⟨B*n,by omega,by omega,a,b,ha,hb,Or.inl (off.symm ▸ hm)⟩

theorem offset_29_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 29≤2*p)
    (many : 11≤((((p+29)/30).primeFactorsList).filter (fun q => q%29 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  apply registered intercepts_29 (by decide) (by decide) hbase large
  have start := seed_29
  omega

theorem offset_59_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 59≤2*p)
    (many : 24≤((((p+59)/60).primeFactorsList).filter (fun q => q%59 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  apply registered intercepts_59 (by decide) (by decide) hbase large
  have start := seed_59
  omega

theorem offset_179_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 179≤2*p)
    (many : 81≤((((p+179)/180).primeFactorsList).filter (fun q => q%179 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  apply registered intercepts_179 (by decide) (by decide) hbase large
  have start := seed_179
  omega

theorem offset_389_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 389≤2*p)
    (many : 187≤((((p+389)/390).primeFactorsList).filter (fun q => q%389 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  apply registered intercepts_389 (by decide) (by decide) hbase large
  have start := seed_389
  omega

theorem offset_419_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 419≤2*p)
    (many : 198≤((((p+419)/420).primeFactorsList).filter (fun q => q%419 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 419) := ⟨by norm_num⟩
  apply registered intercepts_419 (by decide) (by decide) hbase large
  have start := seed_419
  omega

theorem offset_509_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 509≤2*p)
    (many : 247≤((((p+509)/510).primeFactorsList).filter (fun q => q%509 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 509) := ⟨by norm_num⟩
  apply registered intercepts_509 (by decide) (by decide) hbase large
  have start := seed_509
  omega

theorem offset_1019_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 1019≤2*p)
    (many : 498≤((((p+1019)/1020).primeFactorsList).filter (fun q => q%1019 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 1019) := ⟨by norm_num⟩
  apply registered intercepts_1019 (by decide) (by decide) hbase large
  have start := seed_1019
  omega

theorem offset_1259_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 1259≤2*p)
    (many : 612≤((((p+1259)/1260).primeFactorsList).filter (fun q => q%1259 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 1259) := ⟨by norm_num⟩
  apply registered intercepts_1259 (by decide) (by decide) hbase large
  have start := seed_1259
  omega

theorem offset_10709_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 10709≤2*p)
    (many : 5331≤((((p+10709)/10710).primeFactorsList).filter (fun q => q%10709 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 10709) := ⟨by norm_num⟩
  apply registered intercepts_10709 (by decide) (by decide) hbase large
  have start := seed_10709
  omega

theorem offset_21419_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 21419≤2*p)
    (many : 10674≤((((p+21419)/21420).primeFactorsList).filter (fun q => q%21419 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 21419) := ⟨by norm_num⟩
  apply registered intercepts_21419 (by decide) (by decide) hbase large
  have start := seed_21419
  omega

theorem offset_39779_factor_criterion {p : ℕ} (hbase : p%278460=1) (large : 39779≤2*p)
    (many : 19854≤((((p+39779)/39780).primeFactorsList).filter (fun q => q%39779 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  letI : Fact (Nat.Prime 39779) := ⟨by norm_num⟩
  apply registered intercepts_39779 (by decide) (by decide) hbase large
  have start := seed_39779
  omega

end Sierpinski.ScaledGrowth
