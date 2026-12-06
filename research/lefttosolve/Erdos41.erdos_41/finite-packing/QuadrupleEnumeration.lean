module

prelude
public import Init.ByCases
public import WindowEnergyExpansion
public import PrimitiveQuadFibres

@[expose] public section
namespace Erdos41.QuadrupleEnumeration
open IntegerHistogram PrimitiveQuarticMass WindowOverlapCapacity WindowEnergyExpansion
open PrimitiveQuadFibres

theorem mem_pairs {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p∈pairs ys xs ↔ p.1∈xs ∧ p.2∈ys := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.mem_append,List.mem_map,ih,List.mem_cons]
    constructor
    · rintro (⟨y,hy,rfl⟩|⟨hx,hy⟩)
      · exact ⟨Or.inl rfl,hy⟩
      · exact ⟨Or.inr hx,hy⟩
    · rintro ⟨h,hy⟩
      rcases h with eq|hx
      · exact Or.inl ⟨p.2,hy,by cases p; simp_all⟩
      · exact Or.inr ⟨hx,hy⟩

theorem pairs_length {α β : Type} (xs : List α) (ys : List β) :
    (pairs ys xs).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simp [pairs,ih,Nat.add_mul,Nat.add_comm]

theorem pairs_distinct {α β : Type} (xs : List α) (ys : List β) (nx : xs.Nodup) (ny : ys.Nodup) :
    (pairs ys xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nx
    apply List.nodup_append.mpr
    constructor
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ny
      intro u v _ _ ne eq
      exact ne (congrArg Prod.snd eq)
    · refine ⟨ih tail,?_⟩
      intro p hp q hq eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      have member := (mem_pairs xs ys q).mp hq
      have same := congrArg Prod.fst eq
      apply fresh
      rw [show x=q.1 from same]
      exact member.1

def shared (q : Quad) : Bool :=
  decide (q.a=q.c ∨ q.a=q.e ∨ q.b=q.c ∨ q.b=q.e)

abbrev Code := Nat × (Nat × (Nat × Nat))

def encode (q : Quad) : Code :=
  if q.a=q.c then (0,q.b,q.c,q.e) else
  if q.a=q.e then (1,q.b,q.c,q.e) else
  if q.b=q.c then (2,q.a,q.c,q.e) else (3,q.a,q.c,q.e)

def decode (z : Code) : Quad :=
  let (tag,v,c,e) := z
  if tag=0 then ⟨c,v,c,e⟩ else
  if tag=1 then ⟨e,v,c,e⟩ else
  if tag=2 then ⟨v,c,c,e⟩ else ⟨v,e,c,e⟩

private theorem decoded (q : Quad) (isShared : shared q=true) : decode (encode q)=q := by
  obtain ⟨a,b,c,e⟩ := q
  change decide (a=c ∨ a=e ∨ b=c ∨ b=e)=true at isShared
  have h := of_decide_eq_true isShared
  by_cases ac : a=c <;> by_cases ae : a=e <;> by_cases bc : b=c <;>
    simp_all [decode,encode]

private theorem coded (q : Quad) (sites : List Nat)
    (inside : q.a∈sites ∧ q.b∈sites ∧ q.c∈sites ∧ q.e∈sites) :
    encode q ∈ pairs (pairs (pairs sites sites) sites) (List.range 4) := by
  obtain ⟨a,b,c,e⟩ := q
  obtain ⟨ha,hb,hc,he⟩ := inside
  change a∈sites at ha
  change b∈sites at hb
  change c∈sites at hc
  change e∈sites at he
  unfold encode
  split
  · simp only [mem_pairs,List.mem_range]
    exact ⟨by decide,hb,hc,he⟩
  · split
    · simp only [mem_pairs,List.mem_range]
      exact ⟨by decide,hb,hc,he⟩
    · split
      · simp only [mem_pairs,List.mem_range]
        exact ⟨by decide,ha,hc,he⟩
      · simp only [mem_pairs,List.mem_range]
        exact ⟨by decide,ha,hc,he⟩

/-- The four possible shared cross-side coordinates give an injective code
using one tag and just three vertex choices. -/
theorem exceptional_count (rows : List Quad) (sites : List Nat) (nd : rows.Nodup)
    (inside : ∀q∈rows,q.a∈sites ∧ q.b∈sites ∧ q.c∈sites ∧ q.e∈sites)
    (common : ∀q∈rows,shared q=true) : rows.length ≤ 4*sites.length^3 := by
  have codes : (rows.map encode).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro q r hq hr ne eq
    have recover := congrArg decode eq
    rw [decoded q (common q hq),decoded r (common r hr)] at recover
    exact ne recover
  have sub : rows.map encode ⊆ pairs (pairs (pairs sites sites) sites) (List.range 4) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact coded q sites (inside q hq)
  have h := codes.length_le_of_subset sub
  simpa only [List.length_map,pairs_length,List.length_range,Nat.pow_succ,Nat.pow_zero,
    Nat.one_mul,Nat.mul_assoc] using h

/-- The entire exceptional contribution for pair weights w(a)²+w(b)². -/
theorem exceptional_mass (rows : List Quad) (sites : List Nat) (nd : rows.Nodup)
    (inside : ∀q∈rows,q.a∈sites ∧ q.b∈sites ∧ q.c∈sites ∧ q.e∈sites)
    (common : ∀q∈rows,shared q=true) (w : Nat → Int) (M : Int)
    (nonneg : 0≤M) (cap : ∀x∈sites,(w x)^4≤M) :
    total (fun r => ((w r.a)^2+(w r.b)^2)*((w r.c)^2+(w r.e)^2)) rows ≤
      ((4*sites.length^3:Nat):Int)*(4*M) := by
  have h : total (fun r => ((w r.a)^2+(w r.b)^2)*((w r.c)^2+(w r.e)^2)) rows ≤
      total (fun _ => 4*M) rows := by
    apply total_mono
    intro r hr
    obtain ⟨ha,hb,hc,he⟩ := inside r hr
    have a := cap _ ha
    have b := cap _ hb
    have c := cap _ hc
    have e := cap _ he
    have point := pair_product (w r.a) (w r.b) (w r.c) (w r.e)
    omega
  rw [const_total] at h
  have count := exceptional_count rows sites nd inside common
  have cast : (rows.length:Int)≤((4*sites.length^3:Nat):Int) := by omega
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right cast (by omega))

end Erdos41.QuadrupleEnumeration
#print axioms Erdos41.QuadrupleEnumeration.pairs_distinct
#print axioms Erdos41.QuadrupleEnumeration.exceptional_count
#print axioms Erdos41.QuadrupleEnumeration.exceptional_mass
