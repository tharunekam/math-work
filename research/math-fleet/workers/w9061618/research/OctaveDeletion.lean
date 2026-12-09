import E39WeightedDeletion
import E39GapDeletion
import E39SparseCharges
import E39PrimeWitnesses
import OctavePrimeHeight
import CompleteDeletionBound

namespace DenseSidon.MixedRadix.OctaveVolume

noncomputable abbrev deletionBits (k : ℕ) : ℕ := OneWidth.deletions volume k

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

theorem list_size {q r A B k s : ℕ} (xs : List ℕ) (nxs : xs.length ≤ B)
    (hk : 256≤k) (hs : 256≤s) (lowMass : mass s ≤ q) (hit : q ≤ A*B)
    (combined : mass k ≤ q*r) (high : A ≤ 2^(labelBits k)) (low : B ≤ 2^(labelBits s)) :
    (collisionList q r (A*B/q) (A/r) xs).length ≤ 2^(2+deletionBits k) := by
  have cap := (mass_floor s).trans (lowMass.trans (hit.trans (Nat.mul_le_mul high low)))
  rw [←Nat.pow_add] at cap
  have heights : volume s ≤ labelBits k+labelBits s := by
    by_contra! h
    exact (Nat.not_lt_of_ge cap) (Nat.pow_lt_pow_right (by decide : 1<2) h)
  have ex := OneWidth.collision_exponent geometry hk hs heights
  let count := (collisionList q r (A*B/q) (A/r) xs).length
  have start := Nat.mul_le_mul_left count ((mass_floor k).trans combined)
  have vol := collisionList_volume q r A B xs nxs
  have top := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul high high) (Nat.mul_le_mul low low))
  have form : 4*((2^(labelBits k)*2^(labelBits k))*(2^(labelBits s)*2^(labelBits s))) =
      2^(2+((labelBits k+labelBits k)+(labelBits s+labelBits s))) := by simp only [Nat.pow_add]
  have last := Nat.pow_le_pow_right (by decide : 0<2) (show
    2+((labelBits k+labelBits k)+(labelBits s+labelBits s)) ≤ (2+deletionBits k)+volume k by omega)
  rw [←form,Nat.pow_add] at last
  exact Nat.le_of_mul_le_mul_right (start.trans (vol.trans (top.trans last))) (Nat.pow_pos (by decide : 0<2))

noncomputable def cap (k : ℕ) : ℕ := 2^(labelBits k)

private theorem previous {p : ℕ} (hp : eligible p) : 2^(labelBits (height p-1))≤p := by
  have large := height_large hp
  exact (before_height (p:=p) (j:=height p-1) (by omega)).le

noncomputable def lowBlock (s : ℕ) : ℕ := (moduli coords.q 0 s).prod
noncomputable def highBlock (k s : ℕ) : ℕ := (moduli coords.q s (k-s)).prod

noncomputable def witnesses (k s : ℕ) : List Int :=
  collisionList (lowBlock s) (highBlock k s) (cap k*cap s/lowBlock s) (cap k/highBlock k s)
    (oneThrough (cap s))

noncomputable def table (k s : ℕ) : List ℕ := by
  classical
  exact if 257≤k ∧ 257≤s ∧ lowBlock s≤cap k*cap s then
    divisorOwners (fun p => eligible p ∧ height p=k) (2^(labelBits (k-1))) (witnesses k s)
  else []

noncomputable def erased (K : ℕ) : List ℕ :=
  (List.range (K+1)).flatMap fun k => (List.range (k+1)).flatMap fun s => table k s

private theorem modulus_volume {k s : ℕ} (hs : s≤k) :
    mass k ≤ lowBlock s*highBlock k s := by
  have eq := split_mass s (k-s)
  rw [show s+(k-s)=k by omega] at eq
  change mass k ≤ (moduli modulus 0 s).prod*(moduli modulus s (k-s)).prod
  rw [prime_product]
  rw [Nat.mul_comm,eq]

private theorem deletion_mono {k K : ℕ} (lo : 257≤k) (le : k≤K) : deletionBits k≤deletionBits K := by
  have all (n : ℕ) : deletionBits k ≤ deletionBits (k+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      apply ih.trans (OneWidth.deletion_step (by omega : 256≤k+n) ?_)
      have step := (volume_step (k+n)).1
      omega
  simpa only [Nat.add_sub_of_le le] using all (K-k)

private theorem row_length {s k K : ℕ} (sk : s≤k) (kK : k≤K) :
    (table k s).length ≤ 2^(2+deletionBits K) := by
  classical
  by_cases yes : 257≤k ∧ 257≤s ∧ lowBlock s≤cap k*cap s
  · rw [table,if_pos yes,divisorOwners_length]
    have bound : (witnesses k s).length ≤ 2^(2+deletionBits k) :=
      list_size (oneThrough (cap s)) (Nat.le_of_eq (oneThrough_length _))
        (by omega) (by omega) (by change mass s ≤ (moduli modulus 0 s).prod; rw [prime_product]) yes.2.2 (modulus_volume sk) le_rfl le_rfl
    exact bound.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left (deletion_mono yes.1 kK) 2))
  · simp [table,yes]

private theorem flatMap_bound {α β : Type} (f : α → List β) (xs : List α) (cap : Nat)
    (h : ∀ x, x∈xs → (f x).length≤cap) : (xs.flatMap f).length≤xs.length*cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := h a (List.mem_cons_self ..)
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem erased_length (K : ℕ) :
    (erased K).length ≤ (K+1)*(K+1)*2^(2+deletionBits K) := by
  let B := 2^(2+deletionBits K)
  have rows (k : ℕ) (hk : k∈List.range (K+1)) :
      ((List.range (k+1)).flatMap fun s => table k s).length ≤ (K+1)*B := by
    have le : k ≤ K := by have u := List.mem_range.mp hk; omega
    have lens (s : ℕ) (hs : s∈List.range (k+1)) : (table k s).length≤B :=
      row_length (by have u := List.mem_range.mp hs; omega) le
    have r := flatMap_bound _ _ B lens
    rw [List.length_range] at r
    exact r.trans (Nat.mul_le_mul_right B (by omega))
  have t := flatMap_bound _ _ ((K+1)*B) rows
  rw [List.length_range,←Nat.mul_assoc] at t
  exact t

private theorem erased_geometric_aux (K gap : ℕ)
    (gain : ∀ k, 257 ≤ k → deletionBits k + gap ≤ deletionBits (k+1)) :
    (2^gap-1) * (erased K).length + 4*(K+1) ≤ 4*(K+1)*2^(deletionBits K + gap) := by
  let charge (k : ℕ) := ((List.range (k+1)).flatMap (table k)).length
  have empty (k : ℕ) (low : k < 257) : charge k = 0 := by
    have nilRow (s : ℕ) : table k s = [] := by
      classical
      simp [table,show ¬257 ≤ k by omega]
    simp [charge,nilRow]
  have bound (k : ℕ) (le : k ≤ K) : charge k ≤ 4*(K+1)*2^(deletionBits k) := by
    have rows (s : ℕ) (hs : s ∈ List.range (k+1)) :
        (table k s).length ≤ 2^(2+deletionBits k) :=
      row_length (by have h := List.mem_range.mp hs; omega) (Nat.le_refl k)
    have sum := flatMap_bound (table k) (List.range (k+1)) _ rows
    change ((List.range (k+1)).flatMap (table k)).length ≤ _
    calc
      _ ≤ (k+1)*2^(2+deletionBits k) := by simpa only [List.length_range] using sum
      _ ≤ (K+1)*2^(2+deletionBits k) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)
      _ = 4*(K+1)*2^(deletionBits k) := by rw [Nat.pow_add]; ring
  have exactSum := E39WeightedDeletion.actual_size (fun k => (List.range (k+1)).flatMap (table k)) (K+1)
  change (erased K).length = E39WeightedDeletion.chargeSum charge (K+1) at exactSum
  rw [exactSum]
  exact E39GapDeletion.geometric_gap charge deletionBits 257 (4*(K+1)) K gap empty bound gain

private theorem actual_deletion_jump (k : ℕ) (active : 257 ≤ k) :
    deletionBits k + 96 ≤ deletionBits (k+1) :=
  OneWidth.deletion_jump geometry (show 256 ≤ k by omega)
    (show volume k + k ≤ volume (k+1) by have h := (volume_step k).1; omega)

/-- Charge the complete list of erased prime labels at the actual 96-bit increase. -/
theorem erased_gap96 (K : ℕ) :
    (2^96-1)*(erased K).length + 4*(K+1) ≤ 4*(K+1)*2^(deletionBits K+96) :=
  erased_geometric_aux K 96 actual_deletion_jump

/-- Summing the dyadic deletion allowance at the actual height removes one
factor of K+1 from the cumulative deletion bound. -/
theorem erased_geometric (K : ℕ) :
    (erased K).length + 4*(K+1) ≤ 4*(K+1)*2^(deletionBits K + 1) := by
  have h := erased_geometric_aux K 1 (fun k active => by
    have large := actual_deletion_jump k active
    omega)
  change 1*(erased K).length + 4*(K+1) ≤ 4*(K+1)*2^(deletionBits K+1) at h
  simpa only [Nat.one_mul] using h

theorem erased_budget {k : ℕ} (hk : 256≤k) :
    16*(labelBits k*(erased k).length) ≤ 2^(labelBits k) :=
  (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (labelBits k) (erased_length k))).trans
    (OneWidth.supply_room geometry hk)

private theorem sparse_label_separation {i j : ℕ} (active : 257 ≤ i) (lt : i < j) :
    labelBits i + 4 ≤ labelBits j := by
  have jump := actual_deletion_jump i active
  have mono := deletion_mono (k := i+1) (K := j) (by omega) (by omega)
  have wi : LogCritical.width i ≤ LogCritical.width j := by
    unfold LogCritical.width
    exact Nat.succ_le_succ ((Nat.le_log2 (Nat.succ_ne_zero j)).mpr
      ((Nat.log2_self_le (Nat.succ_ne_zero i)).trans (by omega)))
  have li := OneWidth.label_gap geometry (k := i) (by omega)
  have lj := OneWidth.label_gap geometry (k := j) (by omega)
  change labelBits i = deletionBits i + (4*LogCritical.width i+6) at li
  change labelBits j = deletionBits j + (4*LogCritical.width j+6) at lj
  omega

private theorem row_active {k s : ℕ} (active : (table k s).length ≠ 0) :
    257 ≤ k ∧ 257 ≤ s ∧ lowBlock s ≤ cap k*cap s := by
  classical
  by_contra h
  simp [table,h] at active

/-- Keep the two unrounded label exponents in the original collision list.
This permits summing at the lower height before the common volume is cancelled. -/
private theorem row_mass_budget {k s : ℕ} (sk : s ≤ k)
    (active : (table k s).length ≠ 0) :
    2*(labelBits k+labelBits s) ≤ volume k+deletionBits k ∧
    (table k s).length*2^(volume k) ≤ 4*2^(2*(labelBits k+labelBits s)) := by
  classical
  have yes := row_active active
  have floor : 2^(volume s) ≤ 2^(labelBits k+labelBits s) := by
    rw [Nat.pow_add]
    exact (mass_floor s).trans ((show mass s=lowBlock s from (prime_product s).symm).le.trans yes.2.2)
  have overlap : volume s ≤ labelBits k + labelBits s := by
    by_contra! h
    exact (Nat.not_lt_of_ge floor) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  refine ⟨OneWidth.collision_exponent geometry (by omega) (by omega) overlap,?_⟩
  rw [table,if_pos yes,divisorOwners_length]
  have raw := collisionList_volume (lowBlock s) (highBlock k s) (cap k) (cap s)
    (oneThrough (cap s)) (Nat.le_of_eq (oneThrough_length _))
  calc
    (witnesses k s).length * 2^(volume k)
        ≤ (witnesses k s).length * (lowBlock s*highBlock k s) :=
      Nat.mul_le_mul_left _ ((mass_floor k).trans (modulus_volume sk))
    _ ≤ 4*((cap k*cap k)*(cap s*cap s)) := raw
    _ = 4*2^(2*(labelBits k+labelBits s)) := by
      simp only [Nat.two_mul,Nat.pow_add,cap]
      ring

private theorem lower_height_budget (k : ℕ) :
    15*((List.range (k+1)).flatMap (table k)).length ≤ 64*2^(deletionBits k) := by
  let charge (s : ℕ) := (table k s).length
  let bits (s : ℕ) := 2*(labelBits k+labelBits s)
  have separated (i j : ℕ) (lt : i < j) (ai : charge i ≠ 0) (_aj : charge j ≠ 0) :
      bits i + 4 ≤ bits j := by
    have ltBits := sparse_label_separation (row_active ai).2.1 lt
    dsimp [bits]
    omega
  have total := E39SparseCharges.sparse_sum charge bits (2^(volume k)) 4 4 separated
    (k+1) (volume k+deletionBits k+4) (by
      intro s hs active
      obtain ⟨small,bound⟩ := row_mass_budget (k := k) (s := s) (by omega) active
      exact ⟨Nat.add_le_add_right small 4,bound⟩)
  rw [E39WeightedDeletion.actual_size]
  change 15*(E39WeightedDeletion.chargeSum charge (k+1)) ≤ 64*2^(deletionBits k)
  have scaled : (15*E39WeightedDeletion.chargeSum charge (k+1))*2^(volume k) ≤
      (64*2^(deletionBits k))*2^(volume k) := calc
    _ = 15*(E39WeightedDeletion.chargeSum charge (k+1)*2^(volume k)) := Nat.mul_assoc _ _ _
    _ ≤ 4*2^(volume k+deletionBits k+4) := total
    _ = (64*2^(deletionBits k))*2^(volume k) := by
      simp only [Nat.pow_add]
      ring
  exact Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos (by decide : 0 < 2))

/-- Summing the actual deletion lists over both heights costs a fixed
1024/225 factor, uniformly in the terminal height. -/
theorem erased_two_height (K : ℕ) :
    225*(erased K).length ≤ 1024*2^(deletionBits K) ∧
    (erased K).length ≤ 5*2^(deletionBits K) := by
  let row (k : ℕ) := (List.range (k+1)).flatMap (table k)
  let charge (k : ℕ) := (row k).length
  have active (k : ℕ) (nonempty : charge k ≠ 0) : 257 ≤ k := by
    by_contra! low
    have nilRow (s : ℕ) : table k s = [] := by
      classical
      simp [table,show ¬257 ≤ k by omega]
    simp [charge,row,nilRow] at nonempty
  have ht (i j : ℕ) (h : i < j) (a : charge i ≠ 0) (_b : charge j ≠ 0) :
      deletionBits i + 4 ≤ deletionBits j := by
    have jump := actual_deletion_jump i (active i a)
    have rest := deletion_mono (k := i+1) (K := j) (by have p := active i a; omega) (by omega)
    omega
  have full := E39SparseCharges.two_height_budget charge deletionBits K ht (by
    intro k hk nonempty
    exact ⟨deletion_mono (active k nonempty) hk,lower_height_budget k⟩)
  have count := E39WeightedDeletion.actual_size row (K+1)
  change (erased K).length = E39WeightedDeletion.chargeSum charge (K+1) at count
  rw [count]
  exact full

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

theorem erased_mem {a K : ℕ} (pa : eligible a) (size : height a ≤ K)
    (bad : coords.discard eligible a) : a ∈ erased K := by
  have cover := erasedFrom_mem (fun s => oneThrough (cap s))
    (fun d hd => oneThrough_mem.mpr ⟨hd.1.pos,height_cap d⟩)
    (fun _ _ hv => (oneThrough_mem.mp hv).2) pa size bad
  simpa only [erasedFrom,tableFrom,witnessesFrom,erased,table,witnesses] using cover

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
  have floor : Critical.rate*(volume j : ℝ) - (LogCritical.width j : ℝ) < (labelBits j : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have tall : (256 : ℝ) ≤ j := by exact_mod_cast active
  have quadratic : (j : ℝ)*(j : ℝ) ≤ 2*(volume j : ℝ) := by exact_mod_cast geometry.lower j
  have step : (volume (j+1) : ℝ) ≤ (volume j : ℝ)+(j : ℝ)+2 := by
    exact_mod_cast (volume_step j).2
  have width : (LogCritical.width j : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast LogCritical.width_small j
  have coeff := mul_nonneg (show (0 : ℝ) ≤ Critical.rate-2/5 by linarith [Critical.rate_bounds.1])
    (Nat.cast_nonneg (volume j) : (0 : ℝ) ≤ _)
  have square := mul_nonneg (sub_nonneg.mpr tall) (Nat.cast_nonneg j : (0 : ℝ) ≤ _)
  have h : (volume (j+1) : ℝ) ≤ 4*(labelBits j : ℝ) := by
    nlinarith only [floor,tall,quadratic,step,width,coeff,square]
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
  have small := OneWidth.twice_labels_le geometry (k:=k) (by omega)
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
      have base := OneWidth.collision_exponent geometry (k:=k) (s:=s) (by omega) (by omega) overlap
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
    have half := OneWidth.twice_labels_le geometry (k:=k+1) (by omega)
    change 2*labelBits (k+1) ≤ volume (k+1) at half
    have bound := next_volume_vs_label (j:=k) (by omega)
    omega
  have finalBound := E39SparseCharges.moving_weight charge deletionBits labelBits 257 35 K
    inactive perHeight growth (fun k active => by have jump := actual_deletion_jump k active; omega)
  have count := E39WeightedDeletion.actual_size row (K+1)
  change (erasedFrom primeWindow K).length = E39WeightedDeletion.chargeSum charge (K+1) at count
  rw [count]
  omega

end DenseSidon.MixedRadix.OctaveVolume

#print axioms DenseSidon.MixedRadix.OctaveVolume.list_size
#print axioms DenseSidon.MixedRadix.OctaveVolume.erased_budget
#print axioms DenseSidon.MixedRadix.OctaveVolume.erased_mem

#print axioms DenseSidon.MixedRadix.OctaveVolume.erased_geometric

#print axioms DenseSidon.MixedRadix.OctaveVolume.erased_gap96
#print axioms DenseSidon.MixedRadix.OctaveVolume.erased_two_height
#print axioms DenseSidon.MixedRadix.OctaveVolume.erasedFrom_mem
#print axioms DenseSidon.MixedRadix.OctaveVolume.prime_window_erased_mem
#print axioms DenseSidon.MixedRadix.OctaveVolume.prime_window_row_budget
#print axioms DenseSidon.MixedRadix.OctaveVolume.prime_window_height_comparison
#print axioms DenseSidon.MixedRadix.OctaveVolume.prime_window_erased_weighted
