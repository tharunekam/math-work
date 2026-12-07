module
prelude
public import PairWindowBudget
public import Init.ByCases

@[expose] public section
namespace Erdos41.GlobalGapAllocation
open CubicWindowPacking PairWindowBudget

structure Ticket where
  anchor : Nat
  plus : Nat
  minus : Nat
  deriving DecidableEq

def value (r : Ticket) : Int := (r.anchor : Int) + r.plus - r.minus
def first (r : Ticket) : Bool := decide (r.anchor ≤ r.plus)
def proper (P : Nat → Prop) (r : Ticket) : Prop :=
  P r.anchor ∧ P r.plus ∧ P r.minus ∧ r.minus ≠ r.anchor ∧ r.minus ≠ r.plus
def canonical (r : Ticket) : Row :=
  if r.anchor ≤ r.plus then ⟨r.anchor, r.plus, r.minus⟩ else ⟨r.plus, r.anchor, r.minus⟩

private theorem canonical_value (r : Ticket) : (canonical r).signedValue = value r := by
  by_cases h : r.anchor ≤ r.plus <;> simp [canonical, h, Row.signedValue, value, Int.add_comm]

private theorem canonical_valid (P : Nat → Prop) (r : Ticket) (h : proper P r) :
    Valid P (canonical r) := by
  obtain ⟨a,b,c,ca,cb⟩ := h
  by_cases le : r.anchor ≤ r.plus
  · simpa [canonical,le,Valid] using And.intro a (And.intro b (And.intro c (And.intro le (And.intro ca cb))))
  · have rev : r.plus ≤ r.anchor := by omega
    simpa [canonical,le,Valid] using And.intro b (And.intro a (And.intro c (And.intro rev (And.intro cb ca))))

private theorem recover (r s : Ticket) (same : canonical r = canonical s) (side : first r = first s) : r=s := by
  obtain ⟨a,b,c⟩ := r
  obtain ⟨d,e,f⟩ := s
  by_cases ab : a≤b <;> by_cases de : d≤e <;>
    simp [canonical, first, ab, de] at same side <;> simp_all

private theorem avoids (P : Nat → Prop) (uniq : ListTripleBridge.Unique P) (r : Ticket)
    (v : proper P r) (a : Nat) (ha : P a) : value r ≠ (a:Int) := by
  obtain ⟨hx,hy,hz,zx,zy⟩ := v
  intro e
  unfold value at e
  have perm := uniq [r.minus,r.anchor,r.plus] [r.minus,r.minus,a]
    (ListTripleBridge.support_three hz hx hy) (ListTripleBridge.support_three hz hz ha)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hm := perm.cons_inv.mem_iff.mpr (show r.minus∈[r.minus,a] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  exact hm.elim zx zy

/-- Ordered signed records on either orientation fit beside all original sites. -/
private theorem one_side (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (sites : List Nat) (rs : List Ticket) (t : Bool) (u : Int) (W : Nat)
    (ns : sites.Nodup) (nr : rs.Nodup)
    (site : ∀a∈sites,P a ∧ u≤(a:Int) ∧ (a:Int)≤u+W)
    (adm : ∀r∈rs,proper P r ∧ first r=t ∧ u≤value r ∧ value r≤u+W) :
    sites.length+rs.length≤W+1 := by
  let sc (a : Nat) := ((a:Int)-u).toNat
  let tc (r : Ticket) := (value r-u).toNat
  have sn : (sites.map sc).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ns
    intro a b ha hb ne eq
    have ka := (site a ha).2
    have kb := (site b hb).2
    change ((a:Int)-u).toNat=((b:Int)-u).toNat at eq
    omega
  have tn : (rs.map tc).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nr
    intro r s hr hs ne eq
    have ar := adm r hr
    have as' := adm s hs
    apply ne
    apply recover r s _ (ar.2.1.trans as'.2.1.symm)
    apply PairWindowBudget.injective P uniq _ _ (canonical_valid P r ar.1) (canonical_valid P s as'.1)
    rw [canonical_value, canonical_value]
    change (value r-u).toNat=(value s-u).toNat at eq
    have kr := ar.2.2
    have ks := as'.2.2
    omega
  have combined : (sites.map sc ++ rs.map tc).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨sn,tn,?_⟩
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    have va := site a ha
    have vr := adm r hr
    apply avoids P uniq r vr.1 a va.1
    have ks := va.2
    have kr := vr.2.2
    change ((a:Int)-u).toNat=(value r-u).toNat at eq
    omega
  have sub : sites.map sc ++ rs.map tc ⊆ List.range (W+1) := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with hs|hr
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
      have b := (site a ha).2
      change ((a:Int)-u).toNat<W+1
      omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hr
      have b := (adm r hr).2.2
      change (value r-u).toNat<W+1
      omega
  simpa only [List.length_append,List.length_map,List.length_range] using combined.length_le_of_subset sub

private theorem split_length (rs : List Ticket) :
    (rs.filter first).length+(rs.filter fun r => !(first r)).length=rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : first r <;> simp [List.filter_cons,h] <;> omega

/-- Finite two-orientation allocation, including a double charge for each unused site. -/
theorem capacity (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (sites : List Nat) (rs : List Ticket) (u : Int) (W : Nat)
    (ns : sites.Nodup) (nr : rs.Nodup)
    (site : ∀a∈sites,P a ∧ u≤(a:Int) ∧ (a:Int)≤u+W)
    (adm : ∀r∈rs,proper P r ∧ u≤value r ∧ value r≤u+W) :
    2*sites.length+rs.length≤2*(W+1) := by
  have l := one_side P uniq sites (rs.filter first) true u W ns
    (List.Nodup.sublist List.filter_sublist nr) site (by
      intro r hr
      obtain ⟨hin,h⟩ := List.mem_filter.mp hr
      exact ⟨(adm r hin).1,h,(adm r hin).2⟩)
  have h := one_side P uniq sites (rs.filter fun r => !(first r)) false u W ns
    (List.Nodup.sublist List.filter_sublist nr) site (by
      intro r hr
      obtain ⟨hin,h⟩ := List.mem_filter.mp hr
      have e : first r=false := by cases hf : first r <;> simp_all
      exact ⟨(adm r hin).1,e,(adm r hin).2⟩)
  have eq := split_length rs
  omega

end Erdos41.GlobalGapAllocation
#print axioms Erdos41.GlobalGapAllocation.capacity
