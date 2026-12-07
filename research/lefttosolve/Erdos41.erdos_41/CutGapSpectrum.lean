module
prelude
public import ListTripleBridge
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.CutGapSpectrum
open ListTripleBridge

structure Edge (P : Nat → Prop) (side : Nat → Bool) (M d : Nat) where
  lo : Nat
  hi : Nat
  low_mem : P lo
  high_mem : P hi
  low_side : side lo=false
  high_side : side hi=true
  gap : hi=lo+M*d

/-- A global cut of the vertices makes its positive directed quotient labels sum-free. -/
theorem sum_free {P : Nat → Prop} {side : Nat → Bool} {M d e f : Nat}
    (old : Unique P) (a : Edge P side M d) (b : Edge P side M e)
    (c : Edge P side M f) : d+e≠f := by
  intro eq
  have tags := old [a.hi,b.hi,c.lo] [a.lo,b.lo,c.hi]
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact a.high_mem
        · exact b.high_mem
        · exact c.low_mem)
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact a.low_mem
        · exact b.low_mem
        · exact c.high_mem)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero,a.gap,b.gap,c.gap,←eq,Nat.mul_add]; omega)
  let weight (x : Nat) : Nat := if side x then 1 else 0
  have conflict := (tags.map weight).sum_nat
  simp [weight,a.low_side,b.low_side,c.high_side,a.high_side,b.high_side,c.low_side] at conflict

private theorem nodup_on {α β : Type} {ds : List α} (f : α → β) (hd : ds.Nodup)
    (inj : ∀ x∈ds,∀ y∈ds,f x=f y → x=y) : (ds.map f).Nodup := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    constructor
    · intro bad
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp bad
      have same := inj x (List.mem_cons_of_mem a hx) a List.mem_cons_self eq
      exact fresh (same ▸ hx)
    · exact ih tail (fun x hx y hy => inj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

private theorem maximum (a : Nat) (xs : List Nat) : ∃ q ∈ a::xs,∀ x∈a::xs,x≤q := by
  induction xs generalizing a with
  | nil => exact ⟨a,List.mem_cons_self,by simp⟩
  | cons b xs ih =>
    obtain ⟨q,hq,bound⟩ := ih b
    rcases Nat.le_total a q with h|h
    · exact ⟨q,List.mem_cons_of_mem a hq,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) (bound x)⟩
    · exact ⟨a,List.mem_cons_self,fun x hx => (List.mem_cons.mp hx).elim (fun e => by omega)
          (fun h' => Nat.le_trans (bound x h') h)⟩

/-- In [1,H] a finite sum-free set has at most floor((H+1)/2) labels. -/
theorem cardinal (ds : List Nat) (H : Nat) (hd : ds.Nodup)
    (bound : ∀ x∈ds,x≤H) (free : ∀ x∈ds,∀ y∈ds,∀ z∈ds,x+y≠z) :
    2*ds.length≤H+1 := by
  cases ds with
  | nil => simp
  | cons a t =>
    let ds := a::t
    obtain ⟨q,hq,hmax⟩ := maximum a t
    let rev := ds.map (fun x => q-x)
    have nr : rev.Nodup := nodup_on _ hd (fun x hx y hy eq => by
      have := hmax x hx
      have := hmax y hy
      omega)
    have nd : (ds++rev).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hd,nr,?_⟩
      intro x hx z hr eq
      subst z
      obtain ⟨y,hy,same⟩ := List.mem_map.mp hr
      exact free x hx y hy q hq (by have := hmax y hy; omega)
    have sub : ds++rev ⊆ List.range (q+1) := by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_append.mp hx with left|right
      · have := hmax x left
        omega
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp right
        omega
    have size := nd.length_le_of_subset sub
    have top := bound q hq
    simp only [List.length_append,rev,List.length_map,List.length_range,ds] at size
    omega

/-- The finite support cap, with each label connected to its actual oriented B₃ edge. -/
theorem actual {P : Nat → Prop} {side : Nat → Bool} {M H : Nat} (old : Unique P)
    (ds : List Nat) (hd : ds.Nodup) (bound : ∀ d∈ds,d≤H)
    (labels : ∀ d∈ds,Nonempty (Edge P side M d)) : 2*ds.length≤H+1 := by
  apply cardinal ds H hd bound
  intro x hx y hy z hz
  obtain ⟨a⟩ := labels x hx
  obtain ⟨b⟩ := labels y hy
  obtain ⟨c⟩ := labels z hz
  exact sum_free old a b c

end Erdos41.CutGapSpectrum
#print axioms Erdos41.CutGapSpectrum.actual
#print axioms Erdos41.CutGapSpectrum.sum_free
#print axioms Erdos41.CutGapSpectrum.cardinal
