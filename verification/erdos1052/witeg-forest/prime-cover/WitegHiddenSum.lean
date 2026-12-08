prelude
import WitegHiddenBoxes
import WitegTerminalEuler

namespace WitegHiddenSum
open WitegHiddenGeometric WitegHiddenBoxes WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

theorem weight_pos {r s : Rat} (r0 : 0≤r) (s0 : 0≤s) (x : Index) : 0≤weight r s x :=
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
    change 0≤sumBy f ys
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

theorem weight_mono {r s t : Rat} (r0 : 0≤r) (s0 : 0≤s) (st : s≤t) (x : Index) :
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

/-- A distinct list of hidden genuine terminal donors fits inside the
three excluded exponent strips and therefore stays under the exact budget. -/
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

/-- Reserve the weights of any distinct omitted exponent cells whose
successors cannot occur among the genuine donors. -/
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

#print axioms hidden_mass_with_holes
#print axioms hidden_mass
end WitegHiddenSum
