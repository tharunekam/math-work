import ActualModulusHeight
import ConcretePrimeCode
import CoordinatesBounds
import CompleteDeletionBound
import FormalConjecturesForMathlib.Combinatorics.Basic

/-! Critical mixed-radix words and an explicit bounded deletion table. -/

namespace DenseSidon.MixedRadix.ActualVolume

open Critical (rate rate_bounds)
open LogCritical (width width_small width_cap width_step)

def primeLabel (p : ℕ) : Prop := p.Prime ∧ 2^70000 ≤ p
private theorem oldLabel {p : ℕ} (hp : primeLabel p) : largePrime p :=
  ⟨hp.1,(Nat.pow_le_pow_right (by decide : 0<2) (by decide : 50≤70000)).trans hp.2⟩

private theorem readDigit {p j : ℕ} (hp : primeLabel p) (hj : j<height p) :
    ∃ e, primeModulus j<e ∧ e<2*primeModulus j ∧
      p%primeModulus j=DenseSidon.PrimeDigits.base (primeModulus j)^e%primeModulus j := by
  have q := primeModulus_spec j
  have below := modulus_lt hp.2 hj q.2.2
  apply (DenseSidon.PrimeDigits.base_spec q.1).2
  intro zero
  exact (Nat.ne_of_lt below) ((Nat.prime_dvd_prime_iff_eq q.1 hp.1).mp (Nat.dvd_of_mod_eq_zero zero))

noncomputable def coords : Coordinates := by
  classical
  exact { q := primeModulus, g := fun j => DenseSidon.PrimeDigits.base (primeModulus j),
    height := height, digit := fun p j =>
      if h : primeLabel p ∧ j<height p then Classical.choose (readDigit h.1 h.2) else 0 }

theorem valid {p : ℕ} (hp : primeLabel p) : coords.valid p := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    change j<height p at hj
    have data := Classical.choose_spec (readDigit hp hj)
    simpa [coords,hp,hj] using And.intro data.1 data.2.1
  · intro j hj
    change height p≤j at hj
    simp [coords,show ¬j<height p by omega]
  · intro j hj
    change j<height p at hj
    simpa [coords,hp,hj] using (Classical.choose_spec (readDigit hp hj)).2.2

theorem grows (j : ℕ) : 2^(2*j+1)<coords.q j := (primeModulus_spec j).2.1

theorem upper (j : ℕ) : coords.q j≤2^(2*j+2) := (primeModulus_spec j).2.2

theorem coprime (i j : ℕ) (ji : j < i) : Nat.Coprime (coords.q i) (coords.q j) :=
  concreteCode.coprime i j ji


private theorem head_product (s n : ℕ) :
    primeModulus s*(moduli primeModulus (s+1) n).prod =
      (moduli primeModulus s (n+1)).prod := by
  induction n with
  | zero => simp [moduli]
  | succ n ih =>
    simp only [moduli,List.prod_cons] at ih ⊢
    rw [show s+1+n=s+(n+1) by omega]
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using
      congrArg (fun x => primeModulus (s+(n+1))*x) ih

private theorem encoding_capacity (d : ℕ → ℕ) (bounded : ∀ j, d j < 4*primeModulus j)
    (s n : ℕ) :
    encode (fun i => 4*primeModulus (s+i)) (fun i => d (s+i)) n <
      2^(2*n)*(moduli primeModulus s n).prod := by
  induction n generalizing s with
  | zero => simp [encode,moduli]
  | succ n ih =>
    have tail := ih (s+1)
    have carry := Nat.mul_le_mul_left (4*primeModulus s) (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at carry
    have rhs : 2^(2*(n+1))*(moduli primeModulus s (n+1)).prod =
        (4*primeModulus s)*(2^(2*n)*(moduli primeModulus (s+1) n).prod) := by
      rw [←head_product,show 2*(n+1)=2+2*n by omega,Nat.pow_add]
      ring
    rw [rhs]
    simp only [encode,Nat.add_zero]
    have ed : (fun i => d (s+(i+1))) = (fun i => d ((s+1)+i)) := by
      funext i; rw [show s+(i+1)=(s+1)+i by omega]
    have eq : (fun i => 4*primeModulus (s+(i+1))) = (fun i => 4*primeModulus ((s+1)+i)) := by
      funext i; rw [show s+(i+1)=(s+1)+i by omega]
    rw [ed,eq]
    have bound := bounded s
    omega

theorem cutoff_strict (k : ℕ) : cutoff k < cutoff (k+1) := by
  have p : 1<primeModulus k := (primeModulus_spec k).1.one_lt
  have m := mass_pos k
  have mlt : mass k < mass (k+1) := by
    rw [mass_succ]
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right p m
  unfold cutoff
  exact (Nat.mul_lt_mul_of_pos_left mlt (Nat.pow_pos (by decide : 0<2))).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*k≤2*(k+1))))


theorem mass_upper (k : ℕ) : mass k ≤ 2^(k*k+k) := by
  induction k with
  | zero => simp [mass,moduli]
  | succ k ih =>
    have step := Nat.mul_le_mul (primeModulus_spec k).2.2 ih
    have ex : (k+1)*(k+1)+(k+1)=(2*k+2)+(k*k+k) := by ring
    rw [mass_succ,ex,Nat.pow_add]
    exact step

theorem cutoff_upper (k : ℕ) : cutoff k ≤ stageCutoff k := by
  have t := Nat.mul_le_mul_left (2^(2*k)) (mass_upper k)
  simpa only [cutoff,stageCutoff,←Nat.pow_add,show 2*k+(k*k+k)=k*k+3*k by omega] using t

theorem cutoff_window {N s : Nat} (hn : cutoff s ≤ N) :
    ∃ k, s ≤ k ∧ cutoff k ≤ N ∧ N < cutoff (k+1) := by
  have loop (m : Nat) : ∃ k, s ≤ k ∧ cutoff k ≤ cutoff s + m ∧
      cutoff s + m < cutoff (k+1) := by
    induction m with
    | zero => exact ⟨s,Nat.le_refl _,Nat.le_refl _,cutoff_strict s⟩
    | succ m ih =>
      obtain ⟨k,hk,hlo,hhi⟩ := ih
      by_cases h : cutoff s + (m+1) < cutoff (k+1)
      · exact ⟨k,hk,by omega,h⟩
      · have q := cutoff_strict (k+1)
        exact ⟨k+1,by omega,by omega,by omega⟩
  have id : cutoff s + (N-cutoff s) = N := by omega
  simpa [id] using loop (N-cutoff s)


theorem word_below {p k : ℕ} (hp : coords.valid p) (hk : height p ≤ k) : coords.word p < cutoff k := by
  have small (j : ℕ) : coords.digit p j < 4*primeModulus j := by
    have pos : 0<coords.q j := (primeModulus_spec j).1.pos
    have t := (occupancy hp.1 hp.1 pos).2.2
    change coords.digit p j+coords.digit p j < 4*primeModulus j at t
    omega
  have init : coords.word p < cutoff (height p) := by
    simpa only [Coordinates.word,coords,cutoff,mass,Nat.zero_add] using
      encoding_capacity (coords.digit p) small 0 (height p)
  have monotone : Monotone cutoff := (strictMono_nat_of_lt_succ cutoff_strict).monotone
  exact init.trans_le (monotone hk)

theorem injective_words {p r : ℕ} (hp : primeLabel p) (hr : primeLabel r)
    (same : coords.word p=coords.word r) : p=r := by
  have cap (x : ℕ) : x≤2^(height x*height x) :=
    (height_cap x).trans (Nat.pow_le_pow_right (by decide : 0<2) (labels_le_square _))
  have high := height_large hp.2
  exact coords.word_injective grows coprime (valid hp) (valid hr)
    (show 0<height p by omega) (cap p) (cap r) same

noncomputable def cap (k : ℕ) : ℕ := 2^(labels k)

private theorem previous {p : ℕ} (hp : primeLabel p) : 2^(labels (height p-1))≤p := previous_cap hp.2

noncomputable def lowBlock (s : ℕ) : ℕ := (moduli coords.q 0 s).prod
noncomputable def highBlock (k s : ℕ) : ℕ := (moduli coords.q s (k-s)).prod

noncomputable def witnesses (k s : ℕ) : List Int :=
  collisionList (lowBlock s) (highBlock k s) (cap k*cap s/lowBlock s) (cap k/highBlock k s)
    (oneThrough (cap s))

noncomputable def table (k s : ℕ) : List ℕ := by
  classical
  exact if 256≤k ∧ 256≤s ∧ lowBlock s≤cap k*cap s then
    divisorOwners (fun p => primeLabel p ∧ height p=k) (2^(labels (k-1))) (witnesses k s)
  else []

noncomputable def erased (K : ℕ) : List ℕ :=
  (List.range (K+1)).flatMap fun k => (List.range (k+1)).flatMap fun s => table k s

private theorem modulus_volume {k s : ℕ} (hs : s≤k) :
    mass k ≤ lowBlock s*highBlock k s := by
  have eq := split_mass s (k-s)
  rw [show s+(k-s)=k by omega] at eq
  change mass k ≤ mass s*(moduli primeModulus s (k-s)).prod
  rw [Nat.mul_comm,eq]

private theorem modulus_low {s : ℕ} (hs : 0<s) : 2^(s*s)<lowBlock s := by
  simpa [lowBlock] using (modulus_growth coords.q grows 0 s).2 hs

private theorem deletion_mono {k K : ℕ} (lo : 256≤k) (le : k≤K) : deletions k≤deletions K := by
  have rise (j : ℕ) (hj : 256≤j) : deletions j ≤ deletions (j+1) := by
    apply Nat.floor_le_floor
    have v : (volume j:ℝ)+(2*(j:ℝ)+1) ≤ volume (j+1) := by exact_mod_cast (volume_step j).1
    have w : (width (j+1):ℝ) ≤ (width j:ℝ)+1 := by exact_mod_cast width_step j
    have jr : (256:ℝ)≤j := by exact_mod_cast hj
    have m := mul_le_mul_of_nonneg_left v (show 0≤rate by linarith [rate_bounds.1])
    have low := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (show (0:ℝ)≤2*j+1 by positivity)
    nlinarith only [m,w,low,jr]
  have all (d : ℕ) : deletions k ≤ deletions (k+d) := by
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (rise (k+d) (by omega))
  simpa only [Nat.add_sub_of_le le] using all (K-k)

private theorem row_length {s k K : ℕ} (sk : s≤k) (kK : k≤K) :
    (table k s).length ≤ 2^(2+deletions K) := by
  classical
  by_cases yes : 256≤k ∧ 256≤s ∧ lowBlock s≤cap k*cap s
  · rw [table,if_pos yes,divisorOwners_length]
    have bound : (witnesses k s).length ≤ 2^(2+deletions k) :=
      list_size (oneThrough (cap s)) (Nat.le_of_eq (oneThrough_length _))
        (by omega) (by omega) (by rfl) yes.2.2 (modulus_volume sk) le_rfl le_rfl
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
    (erased K).length ≤ (K+1)*(K+1)*2^(2+deletions K) := by
  let B := 2^(2+deletions K)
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

theorem erased_room {k : ℕ} (hk : 64≤k) : (erased k).length ≤ 2^(labels k-13*width k) :=
  (erased_length k).trans (total_height_room hk)

/-- Each actual discarded prime occurs in the counted table, with the same
signed integer and the two heights determined by its word collision. -/
theorem erased_mem {a K : ℕ} (pa : primeLabel a) (size : height a ≤ K)
    (bad : coords.discard primeLabel a) : a ∈ erased K := by
  classical
  obtain ⟨b,c,d,pb,pc,pd,ba,dc,eq,nontrivial⟩ := bad
  have qp (j : ℕ) := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (grows j)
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
    rcases concreteCode.unique_products a b c d (oldLabel pa) (oldLabel pb)
      (oldLabel pc) (oldLabel pd) prod with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nontrivial (Or.inl ⟨rfl,rfl⟩)
    · exact nontrivial (Or.inr ⟨rfl,rfl⟩)
  have ua : a≤cap k := height_cap a
  have ub : b≤cap s := height_cap b
  have uc : c≤cap k := by change c≤cap (height a); rw [lg]; exact height_cap c
  have ud : d≤cap s := by change d≤cap (height b); rw [sh]; exact height_cap d
  have mab := Nat.max_le.mpr ⟨Nat.mul_le_mul ua ub,Nat.mul_le_mul uc ud⟩
  have mac := Nat.max_le.mpr ⟨uc,ua⟩
  have hk : 256≤k := height_large pa.2
  have hs : 256≤s := height_large pb.2
  have lp : 2^(s*s)<lo.prod := modulus_low (by omega)
  have lp0 : 0<lo.prod := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) lp
  have hp0 : 0<hi.prod := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2))
    (modulus_growth coords.q grows s (k-s)).1
  have fits : lowBlock s≤cap k*cap s :=
    (residue_product_bound lo (coprime_moduli _ coprime _ _) low pr).trans mab
  have powcap : 2^(volume s) ≤ 2^(labels k+labels s) := by
    rw [Nat.pow_add]
    exact (volume_floor s).1.trans fits
  have overlap : volume s≤labels k+labels s := by
    by_contra! h
    exact (Nat.not_lt_of_ge powcap) (Nat.pow_lt_pow_right (by decide : 1<2) h)
  obtain ⟨w,mem,nz,div⟩ := collisionList_covers lo hi
    (coprime_moduli _ coprime _ _) (coprime_moduli _ coprime _ _) pa.1.pos bd ac pr low high lp0 hp0
    mab mac (oneThrough (cap s)) (oneThrough_mem.mpr ⟨pd.1.pos,ud⟩)
  have mag := collisionList_magnitude (fun v hv => (oneThrough_mem.mp hv).2) mem
  have sep : 2*(cap k*cap s) < 2^(labels (k-1))*2^(labels (k-1)) :=
    prime_square_separation hk (by omega) overlap le_rfl le_rfl
  have hit : a∈table k s := by
    rw [table,if_pos (show 256≤k ∧ 256≤s ∧ lowBlock s≤cap k*cap s from ⟨hk,hs,fits⟩)]
    exact divisorOwners_mem
      (fun p q (hp : primeLabel p ∧ height p=k) (hq : primeLabel q ∧ height q=k) neq =>
        (Nat.coprime_primes hp.1.1 hq.1.1).mpr neq)
      ⟨pa,rfl⟩ (previous pa) div mem nz (mag.trans_lt sep)
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega), List.mem_flatMap.mpr
    ⟨s,List.mem_range.mpr (by omega),hit⟩⟩

def sidonSet : Set ℕ := coords.word '' {p | coords.survives primeLabel p}

theorem sidonSet_sidon : IsSidon sidonSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  exact coords.survivors_sidon _ ha hb hc hd eq

end DenseSidon.MixedRadix.ActualVolume

#print axioms DenseSidon.MixedRadix.ActualVolume.injective_words
#print axioms DenseSidon.MixedRadix.ActualVolume.erased_room
#print axioms DenseSidon.MixedRadix.ActualVolume.sidonSet_sidon

#print axioms DenseSidon.MixedRadix.ActualVolume.erased_mem
