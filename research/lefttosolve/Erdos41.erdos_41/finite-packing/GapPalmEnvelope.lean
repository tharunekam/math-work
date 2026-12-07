module
prelude
public import PrimitiveQuadFibres

@[expose] public section
namespace Erdos41.GapPalmEnvelope
open IntegerHistogram PrimitiveQuarticMass PrimitiveQuadFibres

private theorem sum_constant {α : Type} (rows : List α) (c : Int) :
    total (fun _ => c) rows = (rows.length:Int)*c := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih => simp [total,ih,Int.add_mul,Int.add_comm]

/-- A fixed four-slot displacement outside the cross-cancellation locus loses
capacity proportional to displacement divided by the containing diameter. -/
theorem envelope (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List Quad) (sites : List Nat) (distinct : rows.Nodup)
    (valid : ∀r∈rows, Admissible P r)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (L : Nat) (diam : ∀x∈sites,x≤L)
    (d : Int) (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d) :
    (rows.length:Int)*(2*L+d) ≤ 4*(sites.length:Int)*L := by
  let lo (x:Nat) : Int := x
  let hi (x:Nat) : Int := ↑(L-x : Nat)
  have slo (x:Nat) : 0≤lo x := by simp [lo]
  have shi (x:Nat) : 0≤hi x := by simp [hi]
  have bound (f : Quad → Nat) (hf : f∈[Quad.a,Quad.b,Quad.c,Quad.e])
      (w : Nat → Int) (hw : ∀x,0≤w x) :
      total (fun r => w (f r)) rows ≤ 2*total w sites := by
    obtain ⟨subset,deg⟩ := marginals P unique rows sites distinct valid covered d fixed f hf
    exact marginal rows sites f w hw subset deg
  have aa := bound Quad.a (by simp) lo slo
  have bb := bound Quad.b (by simp) lo slo
  have cc := bound Quad.c (by simp) hi shi
  have ee := bound Quad.e (by simp) hi shi
  have row_le : total (fun _ => 2*(L:Int)+d) rows ≤
      total (fun r => ((lo r.a+lo r.b)+hi r.c)+hi r.e) rows := by
    apply total_mono
    intro r hr
    have h := fixed r hr
    have hc := diam _ (covered _ hr).2.2.1
    have he := diam _ (covered _ hr).2.2.2
    dsimp [lo,hi]
    omega
  have site_le : total (fun x => lo x+hi x) sites ≤ total (fun _ => (L:Int)) sites := by
    apply total_mono
    intro x hx
    have h := diam x hx
    dsimp [lo,hi]
    omega
  rw [sum_constant,total_add,total_add,total_add] at row_le
  rw [sum_constant,total_add] at site_le
  rw [show 4*(sites.length:Int)*L = 4*((sites.length:Int)*L) by grind]
  omega

/-- A nongap needs no separate primitivity hypothesis. -/
theorem nongap (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List Quad) (sites : List Nat) (distinct : rows.Nodup)
    (coversP : ∀x∈sites,P x)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (L : Nat) (diam : ∀x∈sites,x≤L)
    (d : Int) (excluded : ∀x∈sites,∀y∈sites,(x:Int)-y≠d)
    (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d) :
    (rows.length:Int)*(2*L+d) ≤ 4*(sites.length:Int)*L := by
  apply envelope P unique rows sites distinct _ covered L diam d fixed
  intro r hr
  obtain ⟨ha,hb,hc,he⟩ := covered r hr
  have h := fixed r hr
  refine ⟨coversP _ ha,coversP _ hb,coversP _ hc,coversP _ he,?_,?_,?_,?_⟩
  · have z := excluded _ hb _ he
    omega
  · have z := excluded _ hb _ hc
    omega
  · have z := excluded _ ha _ he
    omega
  · have z := excluded _ ha _ hc
    omega

end Erdos41.GapPalmEnvelope
#print axioms Erdos41.GapPalmEnvelope.envelope
#print axioms Erdos41.GapPalmEnvelope.nongap

