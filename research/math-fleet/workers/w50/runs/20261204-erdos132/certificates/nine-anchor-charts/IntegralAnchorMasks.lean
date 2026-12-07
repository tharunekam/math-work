import IntegralAnchorFrame

namespace Erdos132.IntegralAnchor

/-- Little-endian mask of the first n Boolean answers. -/
def supportMask : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,f => 2*supportMask n (fun i => f (i+1))+(f 0).toNat

theorem mask_bound (n : Nat) (f : Nat → Bool) : supportMask n f < 2^n := by
  induction n generalizing f with
  | zero => decide
  | succ n ih =>
    have bound := ih (fun i => f (i+1))
    simp only [supportMask,Nat.pow_succ]
    cases value : f 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem read_mask (n : Nat) (f : Nat → Bool) (i : Nat) :
    (supportMask n f).testBit i = (decide (i<n) && f i) := by
  induction n generalizing f i with
  | zero => simp [supportMask]
  | succ n ih =>
    let b := supportMask n (fun j => f (j+1))
    have half : (2*b+(f 0).toNat)/2=b := by
      cases h : f 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    cases i with
    | zero =>
      change (2*b+(f 0).toNat).testBit 0=_
      rw [Nat.testBit_zero]
      cases h : f 0 <;> simp [Nat.add_mod]
    | succ i =>
      change (2*b+(f 0).toNat).testBit (i+1)=_
      rw [Nat.testBit_succ,half]
      simpa only [b,Nat.succ_lt_succ_iff] using ih (fun j => f (j+1)) i

theorem anchors_capture {d : Datum} (checked : d.anchors=true) (f : Nat → Bool)
    (large : 9-2*(7-d.lengths.length)+1≤(List.range 9).countP f) :
    ∃ c∈d.charts,(c.pins.1<9 ∧ f c.pins.1=true) ∧
      (c.pins.2.1<9 ∧ f c.pins.2.1=true) ∧ (c.pins.2.2<9 ∧ f c.pins.2.2=true) := by
  let m := supportMask 9 f
  have bound : m<512 := mask_bound 9 f
  have count : (List.range 9).countP m.testBit=(List.range 9).countP f := by
    apply List.countP_congr
    intro i hi
    have small := List.mem_range.mp hi
    simp [m,read_mask,small]
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m (List.mem_range.mpr bound)
  rw [Bool.or_eq_true] at row
  have choose := row.resolve_left (fun lo => by
    have lt := of_decide_eq_true lo
    omega)
  obtain ⟨c,mem,bits⟩ := List.any_eq_true.mp choose
  have hit (i : Nat) (h : m.testBit i=true) : i<9 ∧ f i=true := by
    simpa [m,read_mask] using h
  obtain ⟨ab,cc⟩ := Bool.and_eq_true_iff.mp bits
  obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨c,mem,hit _ aa,hit _ bb,hit _ cc⟩

theorem increasing_triple {i j h : Nat} (ij : i<j) (jh : j<h) (bound : h<9) :
    (i,j,h)∈triList := by
  have ih : i<9 := by omega
  have jj : j<9 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr ih,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr jj,?_⟩
  exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_range.mpr bound,by simp [ij,jh]⟩,rfl⟩

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.mask_bound
#print axioms Erdos132.IntegralAnchor.read_mask
#print axioms Erdos132.IntegralAnchor.anchors_capture
#print axioms Erdos132.IntegralAnchor.increasing_triple
