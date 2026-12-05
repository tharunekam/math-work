import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Integer lag atoms of a finite, cyclically ordered Sidon set. -/

open scoped BigOperators

namespace W91.SingerCyclicLags

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- A cyclic indexing lists the standard residue representatives in increasing order. -/
def ordered (p : ZMod k → ZMod M) : Prop :=
  ∀ ⦃i h : ZMod k⦄, i.val < h.val → (p i).val < (p h).val

/-- Every finite subset admits the required cyclic labeling. Sorting the natural
representatives avoids assigning an artificial order to the additive group. -/
theorem exists_ordered_labels (D : Finset (ZMod M)) (hcard : D.card=k) :
    ∃ p : ZMod k → ZMod M, ordered p ∧ Set.range p=(D : Set (ZMod M)) := by
  classical
  let A : Finset ℕ := D.image ZMod.val
  have hA : A.card=k := (Finset.card_image_of_injective D (ZMod.val_injective M)).trans hcard
  let e := A.orderIsoOfFin hA
  let idx (i : ZMod k) : Fin k := ⟨i.val,i.val_lt⟩
  let p (i : ZMod k) : ZMod M := ((e (idx i)).val : ℕ)
  have hpval (i : ZMod k) : (p i).val=(e (idx i)).val := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (e (idx i)).property
    apply ZMod.val_natCast_of_lt
    rw [← hu]
    exact u.val_lt
  refine ⟨p, ?_, ?_⟩
  · intro i h hlt
    rw [hpval,hpval]
    exact e.strictMono (show idx i < idx h from hlt)
  · ext u
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (e (idx i)).property
      have heq : v=p i := ZMod.val_injective M (he.trans (hpval i).symm)
      exact heq ▸ hv
    · intro hu
      let v : A := ⟨u.val, Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩
      let j := e.symm v
      let i : ZMod k := (j.val : ℕ)
      have hi : idx i=j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      refine ⟨i, ZMod.val_injective M ?_⟩
      rw [hpval,hi]
      exact congrArg Subtype.val (e.apply_symm_apply v)

/-- The nonnegative integer representative of the directed j-lag difference. -/
def distance (p : ZMod k → ZMod M) (i : ZMod k) (j : ℕ) : ℕ :=
  (p (i+(j : ZMod k))-p i).val

private def carry (i : ZMod k) (j : ℕ) : ℕ := if i.val+j < k then 0 else 1

private theorem index_balance (i : ZMod k) (j : ℕ) (hj : j < k) :
    (i+(j : ZMod k)).val+k*carry i j=i.val+j := by
  have hv := ZMod.val_natCast_of_lt hj
  by_cases h : i.val+j < k
  · have hh : i.val+(j : ZMod k).val < k := by rwa [hv]
    rw [ZMod.val_add_of_lt hh, hv]
    simp only [carry, if_pos h, Nat.mul_zero, Nat.add_zero]
  · have hh : k ≤ i.val+(j : ZMod k).val := by rw [hv]; omega
    have he := ZMod.val_add_val_of_le hh
    rw [hv] at he
    simpa only [carry, if_neg h, Nat.mul_one] using he.symm

omit [NeZero M] in
private theorem ordered_le {p : ZMod k → ZMod M} (hp : ordered p)
    {i h : ZMod k} (hh : i.val ≤ h.val) : (p i).val ≤ (p h).val := by
  rcases hh.eq_or_lt with he | he
  · exact le_of_eq (congrArg (fun u => (p u).val) (ZMod.val_injective k he))
  · exact (hp he).le

omit [NeZero M] in
private theorem label_injective {p : ZMod k → ZMod M} (hp : ordered p) :
    Function.Injective p := by
  intro i h he
  apply ZMod.val_injective k
  rcases lt_trichotomy i.val h.val with hl | heq | hr
  · exact False.elim ((hp hl).ne (congrArg ZMod.val he))
  · exact heq
  · exact False.elim ((hp hr).ne (congrArg ZMod.val he.symm))

private theorem position_balance {p : ZMod k → ZMod M} (hp : ordered p)
    (i : ZMod k) (j : ℕ) (hj : j < k) :
    distance p i j+(p i).val=(p (i+(j : ZMod k))).val+M*carry i j := by
  let u := i+(j : ZMod k)
  have he : u.val+k*carry i j=i.val+j := index_balance i j hj
  change (p u-p i).val+(p i).val=(p u).val+M*carry i j
  by_cases h : i.val+j < k
  · simp only [carry, if_pos h, Nat.mul_zero, Nat.add_zero] at he ⊢
    have hle : (p i).val ≤ (p u).val := ordered_le hp (by omega)
    rw [ZMod.val_sub hle, Nat.sub_add_cancel hle]
  · simp only [carry, if_neg h, Nat.mul_one] at he ⊢
    have hlt : (p u).val < (p i).val := hp (by omega : u.val < i.val)
    have hn : p i-p u ≠ 0 := sub_ne_zero.mpr (fun hEq => hlt.ne (congrArg ZMod.val hEq.symm))
    have hneg := ZMod.neg_val (p i-p u)
    rw [neg_sub, if_neg hn, ZMod.val_sub hlt.le] at hneg
    have hib := (p i).val_lt
    omega

private theorem sum_rotate (a : ZMod k) (f : ZMod k → ℕ) :
    (∑ i : ZMod k, f (i+a))=∑ i : ZMod k, f i := by
  exact Fintype.sum_equiv (Equiv.addRight a) (fun i => f (i+a)) f (fun _ => rfl)

private theorem sum_carry (j : ℕ) (hj : j < k) :
    (∑ i : ZMod k, carry i j)=j := by
  have hsum : (∑ i : ZMod k, ((i+(j : ZMod k)).val+k*carry i j)) =
      ∑ i : ZMod k, (i.val+j) := Finset.sum_congr rfl (fun i _ => index_balance i j hj)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  rw [sum_rotate (j : ZMod k) (fun i => i.val)] at hsum
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos k) (Nat.add_left_cancel hsum)

/-- Each j-lag traverses j consecutive arcs. Summing its integer length
over all possible starts charges each arc exactly j times. -/
theorem sum_distance {p : ZMod k → ZMod M} (hp : ordered p) (j : ℕ) (hj : j < k) :
    (∑ i : ZMod k, distance p i j)=j*M := by
  have hsum : (∑ i : ZMod k, (distance p i j+(p i).val)) =
      ∑ i : ZMod k, ((p (i+(j : ZMod k))).val+M*carry i j) :=
    Finset.sum_congr rfl (fun i _ => position_balance hp i j hj)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_rotate (j : ZMod k) (fun i => (p i).val), sum_carry j hj] at hsum
  rw [Nat.mul_comm j M]
  omega

private theorem distance_succ {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k) (j : ℕ)
    (hj : j+1 < k) :
    distance p i (j+1)=distance p i j+distance p (i+(j : ZMod k)) 1 := by
  let u := i+(j : ZMod k)
  have hj' : j < k := by omega
  have hone : 1 < k := by omega
  have hnext : i+((j+1 : ℕ) : ZMod k) = u+1 := by simp [u, add_assoc]
  have ix₁ := index_balance i j hj'
  have ix₂ := index_balance u 1 hone
  have ix₃ := index_balance i (j+1) hj
  rw [hnext] at ix₃
  simp only [Nat.cast_one] at ix₂
  change u.val+k*carry i j=i.val+j at ix₁
  have hc : carry i j+carry u 1=carry i (j+1) := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos k)
    rw [Nat.mul_add]
    omega
  have pp₁ := position_balance hp i j hj'
  have pp₂ := position_balance hp u 1 hone
  have pp₃ := position_balance hp i (j+1) hj
  change distance p i j+(p i).val=(p u).val+M*carry i j at pp₁
  rw [hnext, ← hc, Nat.mul_add] at pp₃
  simp only [Nat.cast_one] at pp₂
  change distance p i (j+1)=distance p i j+distance p u 1
  omega

theorem distance_eq_sum_gaps {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    (j : ℕ) (hj : j < k) :
    distance p i j=∑ h ∈ Finset.range j, distance p (i+(h : ZMod k)) 1 := by
  induction j with
  | zero => simp [distance]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    exact distance_succ hp i j hj

omit [NeZero k] in
private theorem cast_nonzero {j : ℕ} (hj : 0 < j) (hjk : j < k) : (j : ZMod k) ≠ 0 := by
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hjk, ZMod.val_zero] at hh
  omega

theorem distance_bounds {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    {j : ℕ} (hj : 0 < j) (hjk : j < k) : 0 < distance p i j ∧ distance p i j < M := by
  refine ⟨ZMod.val_pos.mpr ?_, ZMod.val_lt _⟩
  intro he
  have hib := label_injective hp (sub_eq_zero.mp he)
  exact cast_nonzero hj hjk (add_eq_left.mp hib)

/-- No two directed positive lag atoms coincide before the full cycle.
The Sidon hypothesis is on the actual labeled subset of the modular group. -/
theorem lag_injective {p : ZMod k → ZMod M} (hp : ordered p)
    (hS : IsSidon (Set.range p)) (J : ℕ) (hJ : J < k) :
    Function.Injective (fun z : ZMod k × Fin J => distance p z.1 (z.2.val+1)) := by
  rintro ⟨i,a⟩ ⟨h,b⟩ he
  have ha : a.val+1 < k := lt_of_le_of_lt a.isLt hJ
  have hb : b.val+1 < k := lt_of_le_of_lt b.isLt hJ
  let s : ZMod k := (a.val+1 : ℕ)
  let t : ZMod k := (b.val+1 : ℕ)
  have hd : p (i+s)-p i=p (h+t)-p h := ZMod.val_injective M he
  have hs : p (i+s)+p h=p (h+t)+p i := sub_eq_sub_iff_add_eq_add.mp hd
  rcases hS _ ⟨i+s,rfl⟩ _ ⟨h+t,rfl⟩ _ ⟨h,rfl⟩ _ ⟨i,rfl⟩ hs with hh | hh
  · have hbase : h=i := label_injective hp hh.2
    subst h
    have hcast : s=t := add_left_cancel (label_injective hp hh.1)
    have hn := congrArg ZMod.val hcast
    change ((a.val+1 : ℕ) : ZMod k).val=((b.val+1 : ℕ) : ZMod k).val at hn
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hn
    have hab : a=b := Fin.ext (by omega)
    subst b
    rfl
  · have bad : i+s=i := label_injective hp hh.1
    exact False.elim (cast_nonzero (by omega : 0<a.val+1) ha (add_eq_left.mp bad))

/-- Mean j after normalization by k/M and averaging over the k start marks. -/
theorem normalized_mean {p : ZMod k → ZMod M} (hp : ordered p) (j : ℕ) (hj : j < k) :
    (∑ i : ZMod k, ((k:ℝ)/(M:ℝ))*(distance p i j:ℝ))/(k:ℝ)=(j:ℝ) := by
  have hs : (∑ i : ZMod k, (distance p i j:ℝ))=(j:ℝ)*(M:ℝ) := by
    exact_mod_cast sum_distance hp j hj
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hM : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  rw [← Finset.mul_sum, hs]
  field_simp [hk,hM]

theorem nine_lag_facts {p : ZMod k → ZMod M} (hp : ordered p)
    (hS : IsSidon (Set.range p)) (hk : 9 < k) :
    Function.Injective (fun z : ZMod k × Fin 9 => distance p z.1 (z.2.val+1)) ∧
      ∀ j : Fin 9, (∑ i : ZMod k, distance p i (j.val+1))=(j.val+1)*M := by
  exact ⟨lag_injective hp hS 9 hk, fun j => sum_distance hp (j.val+1) (lt_of_le_of_lt j.isLt hk)⟩

/-- The nine-lag atom facts apply to the original Sidon finset. -/
theorem nine_lags_of_finset (D : Finset (ZMod M)) (hcard : D.card=k)
    (hS : IsSidon (D : Set (ZMod M))) (hk : 9 < k) :
    ∃ p : ZMod k → ZMod M, ordered p ∧ Set.range p=(D : Set (ZMod M)) ∧
      Function.Injective (fun z : ZMod k × Fin 9 => distance p z.1 (z.2.val+1)) ∧
      ∀ j : Fin 9, (∑ i : ZMod k, distance p i (j.val+1))=(j.val+1)*M := by
  obtain ⟨p,hp,he⟩ := exists_ordered_labels D hcard
  exact ⟨p,hp,he,nine_lag_facts hp (he.symm ▸ hS) hk⟩

end W91.SingerCyclicLags
