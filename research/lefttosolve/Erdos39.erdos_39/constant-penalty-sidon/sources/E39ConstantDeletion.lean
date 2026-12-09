import E39SparseCharges
import E39PrimeWitnesses
import E39ConstantPrimeHeight
import CompleteDeletionBound

namespace DenseSidon.MixedRadix.ConstantOctave
open OctaveVolume (modulus modulus_spec mass volume volume_bounds volume_step prime_product coprime geometry)

noncomputable abbrev deletionBits (k : ℕ) : ℕ := ConstantPenalty.deletions volume k

private theorem product_positive (s n : ℕ) : 0 < (moduli modulus s n).prod := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (modulus_spec (s+n)).1.pos ih

private theorem mass_floor (k : ℕ) : 2^(volume k) ≤ mass k := by
  have positive := product_positive 0 k
  rw [prime_product] at positive
  exact Nat.log2_self_le positive.ne'

private theorem split_mass (s n : ℕ) : (moduli modulus s n).prod * mass s = mass (s+n) := by
  induction n with
  | zero => simp [moduli]
  | succ n ih =>
    rw [Nat.add_succ,mass]
    simp only [moduli,List.prod_cons]
    rw [←ih]
    ring

noncomputable def cap (k : ℕ) : ℕ := 2^(labelBits k)

private theorem previous {p : ℕ} (hp : eligible p) : 2^(labelBits (height p-1))≤p := by
  have large := height_large hp
  exact (before_height (p:=p) (j:=height p-1) (by omega)).le

noncomputable def lowBlock (s : ℕ) : ℕ := (moduli coords.q 0 s).prod
noncomputable def highBlock (k s : ℕ) : ℕ := (moduli coords.q s (k-s)).prod

private theorem modulus_volume {k s : ℕ} (hs : s≤k) :
    mass k ≤ lowBlock s*highBlock k s := by
  have eq := split_mass s (k-s)
  rw [show s+(k-s)=k by omega] at eq
  change mass k ≤ (moduli modulus 0 s).prod*(moduli modulus s (k-s)).prod
  rw [prime_product]
  rw [Nat.mul_comm,eq]

private theorem actual_deletion_jump (k : ℕ) (active : 257 ≤ k) :
    deletionBits k + 96 ≤ deletionBits (k+1) :=
  ConstantPenalty.deletion_jump geometry (show 256 ≤ k by omega)
    (show volume k+k ≤ volume (k+1) by have ht := (volume_step k).1; omega)

private theorem deletion_mono {k K : ℕ} (active : 257≤k) (le : k≤K) :
    deletionBits k ≤ deletionBits K := by
  have advance (n : ℕ) : deletionBits k ≤ deletionBits (k+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have jump := actual_deletion_jump (k+n) (by omega)
      omega
  simpa only [Nat.add_sub_of_le le] using advance (K-k)

private theorem sparse_label_separation {i j : ℕ} (active : 257 ≤ i) (lt : i < j) :
    labelBits i + 4 ≤ labelBits j := by
  have jump := actual_deletion_jump i active
  have mono := deletion_mono (k:=i+1) (K:=j) (by omega) (by omega)
  have li := ConstantPenalty.label_gap geometry (k:=i) (by omega)
  have lj := ConstantPenalty.label_gap geometry (k:=j) (by omega)
  change labelBits i = deletionBits i+11 at li
  change labelBits j = deletionBits j+11 at lj
  omega

private theorem prime_products {a b c d : ℕ} (pa : eligible a) (pc : eligible c) (pd : eligible d)
    (eq : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have div : a ∣ c*d := eq ▸ (dvd_mul_right a b)
  rcases pa.1.dvd_mul.mp div with ac | ad
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pa.1 pc.1).mp ac
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left pa.1.pos eq⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pa.1 pd.1).mp ad
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left pa.1.pos (eq.trans (Nat.mul_comm _ _))⟩

/-- Collision candidates may be restricted to a list of admissible smaller labels
at each height. The same divisor-owner argument then covers every actual deletion. -/
noncomputable def witnessesFrom (small : ℕ → List ℕ) (k s : ℕ) : List Int :=
  collisionList (lowBlock s) (highBlock k s) (cap k*cap s/lowBlock s) (cap k/highBlock k s)
    (small s)

noncomputable def tableFrom (small : ℕ → List ℕ) (k s : ℕ) : List ℕ := by
  classical
  exact if 257≤k ∧ 257≤s ∧ lowBlock s≤cap k*cap s then
    divisorOwners (fun p => eligible p ∧ height p=k) (2^(labelBits (k-1))) (witnessesFrom small k s)
  else []

noncomputable def erasedFrom (small : ℕ → List ℕ) (K : ℕ) : List ℕ :=
  (List.range (K+1)).flatMap fun k => (List.range (k+1)).flatMap fun s => tableFrom small k s

/-- Each actual discarded prime occurs in the counted table, with the same
signed integer and the two heights determined by its word collision. -/
theorem erasedFrom_mem (small : ℕ → List ℕ)
    (includePrime : ∀ d, eligible d → d ∈ small (height d))
    (bounded : ∀ s v, v ∈ small s → v ≤ cap s) {a K : ℕ} (pa : eligible a) (size : height a ≤ K)
    (bad : coords.discard eligible a) : a ∈ erasedFrom small K := by
  classical
  obtain ⟨b,c,d,pb,pc,pd,ba,dc,eq,nontrivial⟩ := bad
  have qp (j : ℕ) : 0 < coords.q j := (modulus_spec j).1.pos
  have independent (i j : ℕ) (h : j < i) : Nat.Coprime (coords.q i) (coords.q j) := (coprime h).symm
  obtain ⟨sh,lg,low,high⟩ := coords.collision_coordinates qp (valid pa) (valid pb)
    (valid pc) (valid pd) ba dc eq
  let k := height a
  let s := height b
  let lo := moduli coords.q 0 s
  let hi := moduli coords.q s (k-s)
  change height b ≤ height a at ba
  change height b = height d at sh
  change height a = height c at lg
  have ac : a≠c := by intro h; subst c; exact nontrivial (Or.inl ⟨rfl,by omega⟩)
  have bd : b≠d := by intro h; subst d; exact nontrivial (Or.inl ⟨by omega,rfl⟩)
  have pr : a*b≠c*d := by
    intro prod
    rcases prime_products pa pc pd prod with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nontrivial (Or.inl ⟨rfl,rfl⟩)
    · exact nontrivial (Or.inr ⟨rfl,rfl⟩)
  have ua : a≤cap k := height_cap a
  have ub : b≤cap s := height_cap b
  have uc : c≤cap k := by change c≤cap (height a); rw [lg]; exact height_cap c
  have ud : d≤cap s := by change d≤cap (height b); rw [sh]; exact height_cap d
  have mab := Nat.max_le.mpr ⟨Nat.mul_le_mul ua ub,Nat.mul_le_mul uc ud⟩
  have mac := Nat.max_le.mpr ⟨uc,ua⟩
  have hk : 257≤k := height_large pa
  have hs : 257≤s := height_large pb
  have lp0 : 0<lo.prod := product_positive 0 s
  have hp0 : 0<hi.prod := product_positive s (k-s)
  have fits : lowBlock s≤cap k*cap s :=
    (residue_product_bound lo (coprime_moduli _ independent _ _) low pr).trans mab
  have powcap : 2^(volume s) ≤ 2^(labelBits k+labelBits s) := by
    rw [Nat.pow_add]
    have lf : mass s=lowBlock s := (prime_product s).symm
    exact (mass_floor s).trans (lf.le.trans fits)
  have overlap : volume s≤labelBits k+labelBits s := by
    by_contra! h
    exact (Nat.not_lt_of_ge powcap) (Nat.pow_lt_pow_right (by decide : 1<2) h)
  obtain ⟨w,mem,nz,div⟩ := collisionList_covers lo hi
    (coprime_moduli _ independent _ _) (coprime_moduli _ independent _ _) pa.1.pos bd ac pr low high lp0 hp0
    mab mac (small s) (by change d ∈ small (height b); rw [sh]; exact includePrime d pd)
  have mag := collisionList_magnitude (bounded s) mem
  have sep : 2*(cap k*cap s) < 2^(labelBits (k-1))*2^(labelBits (k-1)) :=
    by
      have bound := square_separation hk hs overlap
      rw [←Nat.pow_add]
      change 2*(2^(labelBits k)*2^(labelBits s)) < _
      rw [show 2*(2^(labelBits k)*2^(labelBits s))=2^(1+(labelBits k+labelBits s)) by simp [Nat.pow_add]]
      exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have hit : a∈tableFrom small k s := by
    rw [tableFrom,if_pos (show 257≤k ∧ 257≤s ∧ lowBlock s≤cap k*cap s from ⟨hk,hs,fits⟩)]
    exact divisorOwners_mem
      (fun p q (hp : eligible p ∧ height p=k) (hq : eligible q ∧ height q=k) neq =>
        (Nat.coprime_primes hp.1.1 hq.1.1).mpr neq)
      ⟨pa,rfl⟩ (previous pa) div mem nz (mag.trans_lt sep)
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega), List.mem_flatMap.mpr
    ⟨s,List.mem_range.mpr (by omega),hit⟩⟩

noncomputable def primeWindow (s : ℕ) : List ℕ :=
  PrimeWindow.labels (labelBits (s-1)) (cap s)

/-- Every discarded prime label appears in a table enumerating only the primes
from the actual smaller-height window. -/
theorem prime_window_erased_mem {a K : ℕ} (pa : eligible a) (size : height a ≤ K)
    (bad : coords.discard eligible a) : a ∈ erasedFrom primeWindow K := by
  apply erasedFrom_mem primeWindow _ _ pa size bad
  · intro d hd
    exact PrimeWindow.mem_labels.mpr ⟨hd.1,previous hd,height_cap d⟩
  · intro s v hv
    exact (PrimeWindow.mem_labels.mp hv).2.2

/-- The smaller prime's previous label length multiplies the exact table count,
on every pair of heights, with the complete common volume retained. -/
theorem prime_window_row_budget {k s : ℕ} (sk : s ≤ k) :
    (tableFrom primeWindow k s).length*2^(volume k)*labelBits (s-1) ≤
        8*2^(2*(labelBits k+labelBits s)) := by
  classical
  by_cases active : 257≤k ∧ 257≤s ∧ lowBlock s≤cap k*cap s
  · rw [tableFrom,if_pos active,divisorOwners_length]
    have raw := PrimeWindow.collision_charge (lowBlock s) (highBlock k s) (cap k) (cap s)
      (labelBits (s-1))
    have scaled := Nat.mul_le_mul_right (labelBits (s-1)) (Nat.mul_le_mul_left
      (witnessesFrom primeWindow k s).length ((mass_floor k).trans (modulus_volume sk)))
    calc
      _ ≤ (witnessesFrom primeWindow k s).length*(lowBlock s*highBlock k s)*labelBits (s-1) := scaled
      _ ≤ 8*((cap k*cap k)*(cap s*cap s)) := raw
      _ = _ := by simp only [Nat.two_mul,Nat.pow_add,cap]; ring
  · simp [tableFrom,active]

private theorem next_volume_vs_label {j : ℕ} (active : 256 ≤ j) :
    volume (j+1) ≤ 4*labelBits j := by
  have floor : Critical.rate*(volume j : ℝ) - 2 < (labelBits j : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have tall : (256 : ℝ) ≤ j := by exact_mod_cast active
  have quadratic : (j : ℝ)*(j : ℝ) ≤ 2*(volume j : ℝ) := by exact_mod_cast geometry.lower j
  have step : (volume (j+1) : ℝ) ≤ (volume j : ℝ)+(j : ℝ)+2 := by
    exact_mod_cast (volume_step j).2
  have coeff := mul_nonneg (show (0 : ℝ) ≤ Critical.rate-2/5 by linarith [Critical.rate_bounds.1])
    (Nat.cast_nonneg (volume j) : (0 : ℝ) ≤ _)
  have square := mul_nonneg (sub_nonneg.mpr tall) (Nat.cast_nonneg j : (0 : ℝ) ≤ _)
  have h : (volume (j+1) : ℝ) ≤ 4*(labelBits j : ℝ) := by
    nlinarith only [floor,tall,quadratic,step,coeff,square]
  exact_mod_cast h

private theorem prime_row_active {k s : ℕ} (active : (tableFrom primeWindow k s).length ≠ 0) :
    257 ≤ k ∧ 257 ≤ s ∧ lowBlock s ≤ cap k*cap s := by
  classical
  by_contra h
  simp [tableFrom,h] at active

/-- A nonempty upper coefficient forces the smaller volume to be large enough
to pay for the logarithm of a prime at the *larger* height. -/
theorem prime_window_height_comparison {k s : ℕ} (sk : s ≤ k)
    (active : (tableFrom primeWindow k s).length ≠ 0) :
    labelBits k ≤ 4*labelBits (s-1) := by
  classical
  have enabled := prime_row_active active
  have high : highBlock k s ≤ cap k := by
    by_contra! lt
    have zero := Nat.div_eq_of_lt lt
    rw [tableFrom,if_pos enabled,divisorOwners_length] at active
    simp [witnessesFrom,collisionList_length,zero] at active
  have eq : mass s = lowBlock s := (prime_product s).symm
  have ceil : lowBlock s < 2^(volume s+1) := by rw [←eq]; exact Nat.lt_log2_self
  have powers : 2^(volume k) < 2^(volume s+1+labelBits k) := calc
    _ ≤ lowBlock s*highBlock k s := (mass_floor k).trans (modulus_volume sk)
    _ ≤ lowBlock s*cap k := Nat.mul_le_mul_left _ high
    _ < 2^(volume s+1)*cap k := Nat.mul_lt_mul_of_pos_right ceil (Nat.two_pow_pos _)
    _ = _ := (Nat.pow_add _ _ _).symm
  have exponent := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp powers
  have small := ConstantPenalty.twice_labels_le geometry (k:=k) (by omega)
  change 2*labelBits k ≤ volume k at small
  have lower := next_volume_vs_label (j:=s-1) (by omega)
  rw [show s-1+1=s by omega] at lower
  omega

private theorem prime_lower_height_budget (k : ℕ) :
    15*(labelBits k*((List.range (k+1)).flatMap (tableFrom primeWindow k)).length) ≤
        512*2^(deletionBits k) := by
  let charge (s : ℕ) := (tableFrom primeWindow k s).length
  let bits (s : ℕ) := 2*(labelBits k+labelBits s)
  have separated (i j : ℕ) (lt : i < j) (ai : charge i ≠ 0) (_aj : charge j ≠ 0) :
      bits i + 4 ≤ bits j := by
    have lower := sparse_label_separation (prime_row_active ai).2.1 lt
    dsimp [bits]
    omega
  have result := E39SparseCharges.sparse_sum charge bits (2^(volume k)*labelBits k) 32 4
    separated (k+1) (volume k+deletionBits k+4) (by
      intro s hs active
      have sk : s ≤ k := by omega
      have enabled := prime_row_active active
      have overlap : volume s ≤ labelBits k+labelBits s := by
        have bound : 2^(volume s) ≤ 2^(labelBits k+labelBits s) := by
          rw [Nat.pow_add]
          exact (mass_floor s).trans ((show mass s=lowBlock s from (prime_product s).symm).le.trans enabled.2.2)
        exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
      have base := ConstantPenalty.collision_exponent geometry (k:=k) (s:=s) (by omega) (by omega) overlap
      refine ⟨Nat.add_le_add_right base 4,?_⟩
      have comparison := prime_window_height_comparison sk active
      have rowBound := prime_window_row_budget (k:=k) (s:=s) sk
      calc
        charge s*(2^(volume k)*labelBits k) = (charge s*2^(volume k))*labelBits k := (Nat.mul_assoc _ _ _).symm
        _ ≤ (charge s*2^(volume k))*(4*labelBits (s-1)) := Nat.mul_le_mul_left _ comparison
        _ = 4*((charge s*2^(volume k))*labelBits (s-1)) := by ring
        _ ≤ 4*(8*2^(bits s)) := Nat.mul_le_mul_left 4 rowBound
        _ = 32*2^(bits s) := by ring)
  rw [E39WeightedDeletion.actual_size]
  let total := E39WeightedDeletion.chargeSum charge (k+1)
  have scaled : (15*(labelBits k*total))*2^(volume k) ≤
      (512*2^(deletionBits k))*2^(volume k) := calc
    _ = 15*(total*(2^(volume k)*labelBits k)) := by ring
    _ ≤ 32*2^(volume k+deletionBits k+4) := result
    _ = _ := by simp only [Nat.pow_add]; ring
  exact Nat.le_of_mul_le_mul_right scaled (Nat.two_pow_pos _)

/-- Complete cumulative deletion bound with the terminal prime-density
denominator. The factor 70 is independent of both heights. -/
theorem prime_window_erased_weighted (K : ℕ) :
    labelBits K*(erasedFrom primeWindow K).length ≤ 70*2^(deletionBits K) := by
  let row (k : ℕ) := (List.range (k+1)).flatMap (tableFrom primeWindow k)
  let charge (k : ℕ) := (row k).length
  have inactive (k : ℕ) (small : k < 257) : charge k = 0 := by
    have nilRow (s : ℕ) : tableFrom primeWindow k s = [] := by
      classical
      simp [tableFrom,show ¬257 ≤ k by omega]
    simp [charge,row,nilRow]
  have perHeight (k : ℕ) : labelBits k * charge k ≤ 35*2^(deletionBits k) := by
    have bound := prime_lower_height_budget k
    change 15*(labelBits k*charge k) ≤ 512*2^(deletionBits k) at bound
    omega
  have growth (k : ℕ) (large : 257 ≤ k) : labelBits (k+1) ≤ 2*labelBits k := by
    have half := ConstantPenalty.twice_labels_le geometry (k:=k+1) (by omega)
    change 2*labelBits (k+1) ≤ volume (k+1) at half
    have bound := next_volume_vs_label (j:=k) (by omega)
    omega
  have finalBound := E39SparseCharges.moving_weight charge deletionBits labelBits 257 35 K
    inactive perHeight growth (fun k active => by have jump := actual_deletion_jump k active; omega)
  have count := E39WeightedDeletion.actual_size row (K+1)
  change (erasedFrom primeWindow K).length = E39WeightedDeletion.chargeSum charge (K+1) at count
  rw [count]
  omega


noncomputable abbrev erased (k : ℕ) := erasedFrom primeWindow k
theorem erased_mem {a K : ℕ} (pa : eligible a) (size : height a ≤ K)
    (bad : coords.discard eligible a) : a ∈ erased K := prime_window_erased_mem pa size bad
theorem erased_budget {k : ℕ} (active : 256 ≤ k) :
    16*(labelBits k*(erased k).length) ≤ 2^(labelBits k) :=
  ConstantPenalty.prime_supply_room geometry active (prime_window_erased_weighted k)

end DenseSidon.MixedRadix.ConstantOctave
#print axioms DenseSidon.MixedRadix.ConstantOctave.prime_window_row_budget
#print axioms DenseSidon.MixedRadix.ConstantOctave.prime_window_height_comparison
#print axioms DenseSidon.MixedRadix.ConstantOctave.prime_window_erased_weighted
#print axioms DenseSidon.MixedRadix.ConstantOctave.erased_mem
#print axioms DenseSidon.MixedRadix.ConstantOctave.erased_budget
