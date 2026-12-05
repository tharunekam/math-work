module
prelude
public import FourTermShiftMatching
public import Init.Data.List.Pairwise
public import Init.Data.List.Erase
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega

@[expose] public section
namespace Erdos41.PairSumShiftGap
open DifferenceGraph FourTermShiftMatching

structure PairRow where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def PairRow.valid (r : PairRow) (P : Nat → Prop) (t : Int) :=
  P r.a ∧ P r.b ∧ P r.c ∧ P r.d ∧ r.a≤r.b ∧ r.c≤r.d ∧ (r.a:Int)+r.b-r.c-r.d=t

def PairRow.flip (r : PairRow) : PairRow := ⟨r.c,r.d,r.a,r.b⟩
def supportPair (a b : Nat) := if a=b then [a] else [a,b]
def PairRow.pos (r : PairRow) := supportPair r.a r.b
def PairRow.neg (r : PairRow) := supportPair r.c r.d
def PairRow.double (r : PairRow) : Bool := decide (r.a=r.b ∧ r.c=r.d)

private theorem members (a b x : Nat) : x∈supportPair a b ↔ x=a ∨ x=b := by
  unfold supportPair
  split <;> simp_all

private theorem unique_support (a b : Nat) : (supportPair a b).Nodup := by
  unfold supportPair
  split <;> simp_all

private theorem flip_valid {r : PairRow} {P : Nat → Prop} {t : Int} (v : r.valid P t) :
    r.flip.valid P (-t) := by
  obtain ⟨a,b,c,d,ab,cd,eq⟩ := v
  exact ⟨c,d,a,b,cd,ab,show (r.c:Int)+r.d-r.a-r.b= -t by omega⟩

private theorem positive_same (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {r s : PairRow} {x : Nat} {t : Int} (off : ¬Difference P t)
    (vr : r.valid P t) (vs : s.valid P t) (xr : x∈r.pos) (xs : x∈s.pos) : r=s := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨p,q,u,v⟩ := s
  change P a ∧ P b ∧ P c ∧ P d ∧ a≤b ∧ c≤d ∧ (a:Int)+b-c-d=t at vr
  change P p ∧ P q ∧ P u ∧ P v ∧ p≤q ∧ u≤v ∧ (p:Int)+q-u-v=t at vs
  obtain ⟨ha,hb,hc,hd,ab,cd,h⟩ := vr
  obtain ⟨hp,hq,hu,hv,pq,uv,h'⟩ := vs
  rcases (members a b x).mp xr with e | e <;> rcases (members p q x).mp xs with f | f
  · have k := common_positive P uniq ha hb hc hd hq hu hv cd uv off h (by omega)
    obtain ⟨eq,eq',eq''⟩ := k
    have ap : a=p := by omega
    cases ap; cases eq; cases eq'; cases eq''; rfl
  · have k := common_positive P uniq ha hb hc hd hp hu hv cd uv off h (by omega)
    obtain ⟨eq,eq',eq''⟩ := k
    have ap : a=p := by omega
    have bq : b=q := by omega
    cases ap; cases bq; cases eq'; cases eq''; rfl
  · have k := common_positive P uniq hb ha hc hd hq hu hv cd uv off (by omega) (by omega)
    obtain ⟨eq,eq',eq''⟩ := k
    have ap : a=p := by omega
    have bq : b=q := by omega
    cases ap; cases bq; cases eq'; cases eq''; rfl
  · have k := common_positive P uniq hb ha hc hd hp hu hv cd uv off (by omega) (by omega)
    obtain ⟨eq,eq',eq''⟩ := k
    have bq : b=q := by omega
    cases eq; cases bq; cases eq'; cases eq''; rfl

private theorem sign_capacity (rows : List PairRow) (support : PairRow → List Nat)
    (ambient : List Nat) (nd : rows.Nodup) (localNd : ∀ r, (support r).Nodup)
    (inA : ∀ r∈rows, support r ⊆ ambient)
    (key : ∀ r∈rows, ∀ s∈rows, ∀ x∈support r, x∈support s → r=s) :
    (rows.flatMap support).length ≤ ambient.length := by
  have allNd : (rows.flatMap support).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun r _ => localNd r
    · apply List.Pairwise.imp_of_mem _ nd
      intro r s hr hs ne x hx y hy eq
      subst y
      exact ne (key r hr s hs x hx hy)
  apply allNd.length_le_of_subset
  intro x hx
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
  exact inA r hr hx

private theorem double_same (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {r s : PairRow} {t : Int} (off : ¬Difference P t)
    (vr : r.valid P t) (vs : s.valid P t) (dr : r.double=true) (ds : s.double=true) :
    r=s := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨p,q,u,v⟩ := s
  change decide (a=b ∧ c=d)=true at dr
  change decide (p=q ∧ u=v)=true at ds
  obtain ⟨ab,cd⟩ := of_decide_eq_true dr
  obtain ⟨pq,uv⟩ := of_decide_eq_true ds
  subst b; subst d; subst q; subst v
  change P a ∧ P a ∧ P c ∧ P c ∧ a≤a ∧ c≤c ∧ (a:Int)+a-c-c=t at vr
  change P p ∧ P p ∧ P u ∧ P u ∧ p≤p ∧ u≤u ∧ (p:Int)+p-u-u=t at vs
  obtain ⟨ha,_,hc,_,_,_,h⟩ := vr
  obtain ⟨hp,_,hu,_,_,_,h'⟩ := vs
  have ne : a≠c := fun eq => off ⟨a,a,ha,ha,by omega⟩
  have z := FullPairWindows.signed_fiber P uniq ha ha hc ha hp hu ne ne (by omega)
  obtain ⟨cu,zz⟩ := z
  have ap : a=p := by omega
  cases cu; cases ap; rfl

def PairRow.ordinary (r : PairRow) : Bool := decide (r.a≠r.b ∧ r.c≠r.d)

private theorem exact_slots (rs : List PairRow) :
    3*rs.length + (rs.filter PairRow.ordinary).length =
      (rs.flatMap PairRow.pos).length+(rs.flatMap PairRow.neg).length+
      (rs.filter PairRow.double).length := by
  induction rs with
  | nil => simp
  | cons r tl ih =>
    obtain ⟨a,b,c,d⟩ := r
    rcases Classical.em (a=b) with hab|hab <;> rcases Classical.em (c=d) with hcd|hcd <;>
      simp [List.flatMap_cons,PairRow.pos,PairRow.neg,supportPair,
        PairRow.double,PairRow.ordinary,hab,hcd] at ih ⊢ <;> omega

private theorem signed_capacities (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List PairRow) (ambient : List Nat) (t : Int) (off : ¬Difference P t)
    (nd : rows.Nodup) (vr : ∀ r∈rows, r.valid P t)
    (inside : ∀ r∈rows, r.a∈ambient ∧ r.b∈ambient ∧ r.c∈ambient ∧ r.d∈ambient) :
    (rows.flatMap PairRow.pos).length ≤ ambient.length ∧
      (rows.flatMap PairRow.neg).length ≤ ambient.length := by
  have pos := sign_capacity rows PairRow.pos ambient nd (fun r => unique_support r.a r.b)
      (by
        intro r hr x hx
        rcases (members r.a r.b x).mp hx with e|e <;> subst x
        · exact (inside r hr).1
        · exact (inside r hr).2.1)
      (fun r hr s hs _ hx hy => positive_same P uniq off (vr r hr) (vr s hs) hx hy)
  have minus : ¬Difference P (-t) := by
    rintro ⟨a,b,ha,hb,h⟩
    exact off ⟨b,a,hb,ha,by omega⟩
  have neg := sign_capacity rows PairRow.neg ambient nd (fun r => unique_support r.c r.d)
      (by
        intro r hr x hx
        rcases (members r.c r.d x).mp hx with e|e <;> subst x
        · exact (inside r hr).2.2.1
        · exact (inside r hr).2.2.2)
      (by
        intro r hr s hs x hx hy
        have z := positive_same P uniq minus (flip_valid (vr r hr)) (flip_valid (vr s hs)) hx hy
        exact congrArg PairRow.flip z)
  exact ⟨pos, neg⟩

/-- Every shifted pair sum outside the original difference set consumes three
signed vertex slots, except for one possible double-to-double record. -/
theorem off_difference_gap (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List PairRow) (ambient : List Nat) (t : Int) (off : ¬Difference P t)
    (nd : rows.Nodup) (vr : ∀ r∈rows, r.valid P t)
    (inside : ∀ r∈rows, r.a∈ambient ∧ r.b∈ambient ∧ r.c∈ambient ∧ r.d∈ambient) :
    3*rows.length ≤ 2*ambient.length+1 := by
  obtain ⟨pos,neg⟩ := signed_capacities P uniq rows ambient t off nd vr inside
  have single : (rows.filter PairRow.double).length≤1 := by
    cases hf : rows.filter PairRow.double with
    | nil => simp
    | cons r tail =>
      cases tail with
      | nil => simp
      | cons s rest =>
        have rr : r∈rows.filter PairRow.double := by rw [hf]; simp
        have ss : s∈rows.filter PairRow.double := by rw [hf]; simp
        obtain ⟨hr,dr⟩ := List.mem_filter.mp rr
        obtain ⟨hs,ds⟩ := List.mem_filter.mp ss
        have eq := double_same P uniq off (vr r hr) (vr s hs) dr ds
        have distinct : (rows.filter PairRow.double).Nodup := nd.filter PairRow.double
        rw [hf,List.nodup_cons] at distinct
        exact False.elim (distinct.1 (by simp [eq]))
  have total := exact_slots rows
  omega

/-- Exact deficit counts four-distinct rows and unused signed slots. The
double-to-double correction vanishes when t is outside twice the difference set. -/
theorem slot_deficit (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List PairRow) (ambient : List Nat) (t : Int) (off : ¬Difference P t)
    (nd : rows.Nodup) (vr : ∀ r∈rows, r.valid P t)
    (inside : ∀ r∈rows, r.a∈ambient ∧ r.b∈ambient ∧ r.c∈ambient ∧ r.d∈ambient) :
    3*rows.length + (rows.filter PairRow.ordinary).length +
        (ambient.length - (rows.flatMap PairRow.pos).length) +
        (ambient.length - (rows.flatMap PairRow.neg).length) =
      2*ambient.length + (rows.filter PairRow.double).length := by
  obtain ⟨pos, neg⟩ := signed_capacities P uniq rows ambient t off nd vr inside
  have exactCount := exact_slots rows
  omega

/-- At an off-difference shift outside twice the difference set, the bound
is exactly 2n/3 even when both signs admit repeated summands. -/
theorem off_twice_difference_gap (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List PairRow) (ambient : List Nat) (t : Int) (off : ¬Difference P t)
    (nd : rows.Nodup) (vr : ∀ r∈rows, r.valid P t)
    (inside : ∀ r∈rows, r.a∈ambient ∧ r.b∈ambient ∧ r.c∈ambient ∧ r.d∈ambient)
    (noHalf : ∀ d : Int, Difference P d → t ≠ 2*d) :
    3*rows.length + (rows.filter PairRow.ordinary).length ≤ 2*ambient.length := by
  have empty : rows.filter PairRow.double = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨h,dbl⟩ := List.mem_filter.mp hr
    obtain ⟨a,b,c,d⟩ := r
    change decide (a=b ∧ c=d)=true at dbl
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true dbl
    obtain ⟨ha,_,hc,_,_,_,equation⟩ := vr _ h
    exact noHalf ((a:Int)-c) ⟨a,c,ha,hc,rfl⟩ (by dsimp at equation; omega)
  have total := slot_deficit P uniq rows ambient t off nd vr inside
  rw [empty] at total
  simp only [List.length_nil,Nat.add_zero] at total
  omega

theorem odd_shift_gap (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List PairRow) (ambient : List Nat) (t : Int) (off : ¬Difference P t)
    (nd : rows.Nodup) (vr : ∀ r∈rows, r.valid P t)
    (inside : ∀ r∈rows, r.a∈ambient ∧ r.b∈ambient ∧ r.c∈ambient ∧ r.d∈ambient)
    (odd : t % 2 = 1) :
    3*rows.length + (rows.filter PairRow.ordinary).length ≤ 2*ambient.length := by
  apply off_twice_difference_gap P uniq rows ambient t off nd vr inside
  intro d _ eq
  omega

def PairSum (P : Nat → Prop) (z : Int) : Prop :=
  ∃ a b : Nat, P a ∧ P b ∧ z=(a:Int)+b

/-- At any true nonzero difference, the whole pair-sum overlap is a single
translate of P. This identifies its exact finite multiplicity. -/
theorem on_difference_readout (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {a b : Nat} {z : Int} (ha : P a) (hb : P b) (ne : a≠b) :
    (PairSum P z ∧ PairSum P (z-((a:Int)-b))) ↔ ∃ c : Nat, P c ∧ z=(a:Int)+c := by
  constructor
  · rintro ⟨⟨x,y,hx,hy,ez⟩,⟨u,v,hu,hv,fz⟩⟩
    have supp (i j k : Nat) (hi : P i) (hj : P j) (hk : P k) :
        ∀ n, n∈[i,j,k] → P n := by
      intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl <;> assumption
    have perm := uniq [x,y,b] [u,v,a] (supp x y b hx hy hb) (supp u v a hu hv ha) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have mem := perm.mem_iff.mpr (show a∈[u,v,a] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq
    · exact ⟨y,hy,by omega⟩
    · exact ⟨x,hx,by omega⟩
    · exact False.elim (ne eq)
  · rintro ⟨c,hc,h⟩
    exact ⟨⟨a,c,ha,hc,h⟩,⟨b,c,hb,hc,by omega⟩⟩

end Erdos41.PairSumShiftGap
#print axioms Erdos41.PairSumShiftGap.off_difference_gap
#print axioms Erdos41.PairSumShiftGap.on_difference_readout
#print axioms Erdos41.PairSumShiftGap.slot_deficit
#print axioms Erdos41.PairSumShiftGap.off_twice_difference_gap
#print axioms Erdos41.PairSumShiftGap.odd_shift_gap
