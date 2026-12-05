module

prelude
public import QuadrupleEnumeration
public import WindowTestLower

@[expose] public section
namespace Erdos41.CubicPairWeightBound
open IntegerHistogram FiniteWindowDuality PrimitiveQuarticMass WindowEnergyExpansion
open PrimitiveQuadFibres QuadrupleEnumeration

abbrev PairEntry := Nat × Nat
abbrev Record := PairEntry × PairEntry

def asQuad (r : Record) : Quad := ⟨r.1.1,r.1.2,r.2.1,r.2.2⟩
def value (p : PairEntry) : Int := (p.1:Int)+p.2
def weight (w : Nat → Int) (p : PairEntry) : Int := (w p.1)^2+(w p.2)^2

private theorem inject {r s : Record} (e : asQuad r=asQuad s) : r=s := by
  obtain ⟨⟨a,b⟩,c,e'⟩ := r
  obtain ⟨⟨i,j⟩,k,l⟩ := s
  simp_all [asQuad]

private theorem mapped_distinct (rows : List Record) (nd : rows.Nodup) :
    (rows.map asQuad).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro r s _ _ different eq
  exact different (inject eq)

private theorem when_sum {α : Type} (rows : List α) (p : α → Bool) (f : α → Int) :
    total (fun r => if p r then f r else 0) rows=total f (rows.filter p) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases h : p r <;> simp [total,List.filter_cons,h,ih]

/-- Complete finite B₃ squared smoothing upper bound with pair weights
w(a)²+w(b)². The centers are any distinct list of integers. -/
theorem energy (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites)) (w : Nat → Int) (M : Int)
    (positive : 0≤M) (cap : ∀x∈sites,(w x)^4≤M)
    (H : Nat) (centers : List Int) (distinct : centers.Nodup) :
    total (fun t => (mass (pairs sites sites) value (weight w) H t)^2) centers ≤
      ((H*H:Nat):Int)*(8*total (fun x => (w x)^4) sites) +
      (((4*sites.length^3:Nat):Int)*(4*M))*(H:Int) := by
  let es := pairs sites sites
  let rs := pairs es es
  let prim (r : Record) := !(QuadrupleEnumeration.shared (asQuad r))
  let pr := rs.filter prim
  let sh := rs.filter fun r => !(prim r)
  let wr (r : Record) := weight w r.1*weight w r.2
  have nes : es.Nodup := pairs_distinct sites sites nd nd
  have nrs : rs.Nodup := pairs_distinct es es nes nes
  have npr : pr.Nodup := List.Nodup.sublist List.filter_sublist nrs
  have nsh : sh.Nodup := List.Nodup.sublist List.filter_sublist nrs
  have members (r : Record) (hr : r∈rs) :
      (asQuad r).a∈sites ∧ (asQuad r).b∈sites ∧ (asQuad r).c∈sites ∧ (asQuad r).e∈sites := by
    obtain ⟨left,right⟩ := (mem_pairs es es r).mp hr
    obtain ⟨a,b⟩ := (mem_pairs sites sites r.1).mp left
    obtain ⟨c,e⟩ := (mem_pairs sites sites r.2).mp right
    exact ⟨a,b,c,e⟩
  have primitiveBudget (d : Int) :
      total (fun r : Record => if value r.1-value r.2=d then wr r else 0) pr ≤
        8*total (fun x => (w x)^4) sites := by
    let matches (r : Record) := decide (value r.1-value r.2=d)
    let sub := pr.filter matches
    have nsub : sub.Nodup := List.Nodup.sublist List.filter_sublist npr
    have in_sub {q : Quad} (hq : q∈sub.map asQuad) :
        q.a∈sites ∧ q.b∈sites ∧ q.c∈sites ∧ q.e∈sites ∧
        QuadrupleEnumeration.shared q=false ∧ (q.a:Int)+q.b-q.c-q.e=d := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hp,eq⟩ := List.mem_filter.mp hr
      obtain ⟨all,good⟩ := List.mem_filter.mp hp
      obtain ⟨ha,hb,hc,he⟩ := members r all
      have hh : QuadrupleEnumeration.shared (asQuad r)=false := by
        cases h : QuadrupleEnumeration.shared (asQuad r) <;> simp_all [prim]
      have offset : value r.1-value r.2=d := of_decide_eq_true eq
      change (r.1.1:Int)+r.1.2-((r.2.1:Int)+r.2.2)=d at offset
      exact ⟨ha,hb,hc,he,hh,by change (r.1.1:Int)+r.1.2-r.2.1-r.2.2=d; omega⟩
    have bound := PrimitiveQuadFibres.weighted_pairs (fun x => x∈sites) unique
      (sub.map asQuad) sites (mapped_distinct sub nsub)
      (by
        intro q hq
        obtain ⟨a,b,c,e,noShare,_⟩ := in_sub hq
        have ne : ¬(q.a=q.c ∨ q.a=q.e ∨ q.b=q.c ∨ q.b=q.e) := by
          simpa [QuadrupleEnumeration.shared] using noShare
        exact ⟨a,b,c,e,fun h => ne (Or.inl h),fun h => ne (Or.inr (Or.inl h)),
          fun h => ne (Or.inr (Or.inr (Or.inl h))),fun h => ne (Or.inr (Or.inr (Or.inr h)))⟩)
      (by
        intro q hq
        obtain ⟨a,b,c,e,_,_⟩ := in_sub hq
        exact ⟨a,b,c,e⟩) d (fun q hq => (in_sub hq).2.2.2.2.2) w
    rw [WindowEnergyExpansion.total_map] at bound
    have exactSum := when_sum pr matches wr
    have original : total (fun r : Record => if value r.1-value r.2=d then wr r else 0) pr =
        total wr sub := by simpa [matches,sub] using exactSum
    rw [original]
    exact bound
  have exceptional : total wr sh ≤ ((4*sites.length^3:Nat):Int)*(4*M) := by
    have bound := exceptional_mass (sh.map asQuad) sites (mapped_distinct sh nsh)
      (by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact members r (List.mem_filter.mp hr).1)
      (by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        have yes := (List.mem_filter.mp hr).2
        cases h : QuadrupleEnumeration.shared (asQuad r) <;> simp_all [prim])
      w M positive cap
    rw [WindowEnergyExpansion.total_map] at bound
    exact bound
  have weightedNonneg (p : PairEntry) : 0≤weight w p :=
    Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
  have full := WindowEnergyExpansion.bounded es value (weight w) H centers distinct pr sh
    (List.filter_append_perm prim rs).symm weightedNonneg _ primitiveBudget
  have final := Int.mul_le_mul_of_nonneg_right exceptional (show 0≤(H:Int) by omega)
  exact Int.le_trans full (Int.add_le_add_left final _)

/-- Integer weighted one-sided test inequality for an actual B₃ row.
The lower and covering hypotheses involve only individual pair sums and
the finite list of observed centers. -/
theorem test (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites)) (w : Nat → Int) (M : Int)
    (positive : 0≤M) (cap : ∀x∈sites,(w x)^4≤M)
    (H : Nat) (centers : List Int) (distinct : centers.Nodup)
    (g : Int → Int) (model : PairEntry → Int)
    (modelPos : ∀p∈pairs sites sites,0≤model p)
    (cover : ∀p∈pairs sites sites,∀u : Nat,u<H → value p-u∈centers)
    (testLower : ∀p∈pairs sites sites,∀t∈centers,
      band H (value p) t=true → model p≤g t) :
    ((H:Int)*total (fun p => weight w p*model p) (pairs sites sites))^2 ≤
      (((H*H:Nat):Int)*(8*total (fun x => (w x)^4) sites) +
       (((4*sites.length^3:Nat):Int)*(4*M))*(H:Int)) *
      total (fun t => (g t)^2) centers := by
  have e := energy sites nd unique w M positive cap H centers distinct
  have lower := WindowTestLower.full (pairs sites sites) value (weight w) H centers g model
    (fun p _ => Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)) modelPos cover testLower
  have gpos (xs : List Int) : 0≤total (fun t => (g t)^2) xs := by
    induction xs with
    | nil => simp [total]
    | cons t ts ih => exact Int.add_nonneg (Int.sq_nonneg _) ih
  exact Int.le_trans lower (Int.mul_le_mul_of_nonneg_right e (gpos centers))

end Erdos41.CubicPairWeightBound
#print axioms Erdos41.CubicPairWeightBound.energy
#print axioms Erdos41.CubicPairWeightBound.test
