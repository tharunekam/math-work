module

prelude
public import CubicPairWeightBound
public import PairRowCharges

@[expose] public section
namespace Erdos41.PairChargeEnergy
open IntegerHistogram FiniteWindowDuality PrimitiveQuarticMass WindowEnergyExpansion
open PrimitiveQuadFibres QuadrupleEnumeration CubicPairWeightBound

private theorem mapped_distinct (rows : List Record) (nd : rows.Nodup) :
    (rows.map asQuad).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro r s _ _ ne eq
  exact ne (congrArg (fun q : Quad => ((q.a,q.b),(q.c,q.e))) eq)

private theorem when_sum {α : Type} (rows : List α) (p : α → Bool) (f : α → Int) :
    total (fun r => if p r then f r else 0) rows=total f (rows.filter p) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases h : p r <;> simp [total,List.filter_cons,h,ih]

/-- The ordered pair weights may vary independently. Their two endpoint
charges control the primitive discrepancy and their maximum vertex charge
controls the exceptional rows with a shared coordinate. -/
theorem energy (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (charge : Nat → Int) (pair : Nat → Nat → Int) (M : Int)
    (nonneg : ∀x,0≤charge x) (positive : 0≤M) (cap : ∀x∈sites,charge x≤M)
    (pairPos : ∀x y,0≤pair x y)
    (admissible : ∀x∈sites,∀y∈sites,2*(pair x y)^2≤charge x+charge y)
    (H : Nat) (centers : List Int) (distinct : centers.Nodup) :
    total (fun t => (mass (pairs sites sites) value (fun p => pair p.1 p.2) H t)^2) centers ≤
      ((H*H:Nat):Int)*(2*total charge sites) +
      (((4*sites.length^3:Nat):Int)*M)*(H:Int) := by
  let es := pairs sites sites
  let rs := pairs es es
  let prim (r : Record) := !(QuadrupleEnumeration.shared (asQuad r))
  let pr := rs.filter prim
  let sh := rs.filter fun r => !(prim r)
  let wr (r : Record) := pair r.1.1 r.1.2*pair r.2.1 r.2.2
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
        2*total charge sites := by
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
    have bound := PairRowCharges.primitive_budget (fun x => x∈sites) unique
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
        exact ⟨a,b,c,e⟩) d (fun q hq => (in_sub hq).2.2.2.2.2) charge nonneg pair admissible
    rw [WindowEnergyExpansion.total_map] at bound
    have exactSum := when_sum pr matches wr
    have original : total (fun r : Record => if value r.1-value r.2=d then wr r else 0) pr =
        total wr sub := by simpa [matches,sub] using exactSum
    rw [original]
    exact bound
  have exceptional : total wr sh ≤ ((4*sites.length^3:Nat):Int)*M := by
    have count := exceptional_count (sh.map asQuad) sites (mapped_distinct sh nsh)
      (by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact members r (List.mem_filter.mp hr).1)
      (by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        have yes := (List.mem_filter.mp hr).2
        cases h : QuadrupleEnumeration.shared (asQuad r) <;> simp_all [prim])
    have cast : (sh.length:Int)≤((4*sites.length^3:Nat):Int) := by
      simp only [List.length_map] at count
      omega
    have point : total wr sh≤total (fun _ => M) sh := by
      apply PrimitiveQuarticMass.total_mono
      intro r hr
      obtain ⟨a,b,c,d⟩ := members r (List.mem_filter.mp hr).1
      have bound := PairRowCharges.row_charge _ _ _ _ _ _
        (admissible _ a _ b) (admissible _ c _ d)
      have ca := cap _ a
      have cb := cap _ b
      have cc := cap _ c
      have cd := cap _ d
      change 4*wr r≤charge (asQuad r).a+charge (asQuad r).b+
        charge (asQuad r).c+charge (asQuad r).e at bound
      omega
    rw [WindowOverlapCapacity.const_total] at point
    exact Int.le_trans point (Int.mul_le_mul_of_nonneg_right cast positive)
  have full := WindowEnergyExpansion.bounded es value (fun p => pair p.1 p.2) H centers distinct pr sh
    (List.filter_append_perm prim rs).symm (fun p => pairPos p.1 p.2) _ primitiveBudget
  have final := Int.mul_le_mul_of_nonneg_right exceptional (show 0≤(H:Int) by omega)
  exact Int.le_trans full (Int.add_le_add_left final _)


/-- Finite Cauchy test for a pair table with arbitrary endpoint charges. -/
theorem test (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (charge : Nat → Int) (pair : Nat → Nat → Int) (M : Int)
    (nonneg : ∀x,0≤charge x) (positive : 0≤M) (cap : ∀x∈sites,charge x≤M)
    (pairPos : ∀x y,0≤pair x y)
    (admissible : ∀x∈sites,∀y∈sites,2*(pair x y)^2≤charge x+charge y)
    (H : Nat) (centers : List Int) (distinct : centers.Nodup)
    (g : Int → Int) (model : PairEntry → Int)
    (modelPos : ∀p∈pairs sites sites,0≤model p)
    (cover : ∀p∈pairs sites sites,∀u : Nat,u<H → value p-u∈centers)
    (testLower : ∀p∈pairs sites sites,∀t∈centers,
      band H (value p) t=true → model p≤g t) :
    ((H:Int)*total (fun p => pair p.1 p.2*model p) (pairs sites sites))^2 ≤
      (((H*H:Nat):Int)*(2*total charge sites) +
       (((4*sites.length^3:Nat):Int)*M)*(H:Int)) *
      total (fun t => (g t)^2) centers := by
  have e := energy sites nd unique charge pair M nonneg positive cap pairPos admissible H centers distinct
  have lower := WindowTestLower.full (pairs sites sites) value (fun p => pair p.1 p.2) H centers g model
    (fun p _ => pairPos p.1 p.2) modelPos cover testLower
  have gpos (xs : List Int) : 0≤total (fun t => (g t)^2) xs := by
    induction xs with
    | nil => simp [total]
    | cons t ts ih => exact Int.add_nonneg (Int.sq_nonneg _) ih
  exact Int.le_trans lower (Int.mul_le_mul_of_nonneg_right e (gpos centers))

end Erdos41.PairChargeEnergy
#print axioms Erdos41.PairChargeEnergy.energy
#print axioms Erdos41.PairChargeEnergy.test
