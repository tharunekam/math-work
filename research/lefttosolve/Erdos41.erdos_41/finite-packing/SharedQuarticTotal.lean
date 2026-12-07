module
prelude
public import QuadrupleEnumeration
public import OldGapPairBudget

@[expose] public section
namespace Erdos41.SharedQuarticTotal
open IntegerHistogram PrimitiveQuarticMass PrimitiveQuadFibres WindowEnergyExpansion
open WindowOverlapCapacity QuadrupleEnumeration FiniteWindowDuality

abbrev Triple := Nat × (Nat × Nat)
def triples (s : List Nat) := pairs (pairs s s) s
def table (s : List Nat) := (pairs (triples s) (List.range 4)).map decode

private theorem covers (s : List Nat) (q : Quad)
    (inside : q.a∈s ∧ q.b∈s ∧ q.c∈s ∧ q.e∈s) (share : shared q=true) : q∈table s := by
  obtain ⟨a,b,c,e⟩ := q
  obtain ⟨ha,hb,hc,he⟩ := inside
  change decide (a=c ∨ a=e ∨ b=c ∨ b=e)=true at share
  rcases of_decide_eq_true share with ab|ae|bc|be
  · subst a
    apply List.mem_map.mpr
    refine ⟨(0,b,c,e),?_,rfl⟩
    simp only [triples,mem_pairs,List.mem_range]
    exact ⟨by decide,hb,hc,he⟩
  · subst a
    apply List.mem_map.mpr
    refine ⟨(1,b,c,e),?_,rfl⟩
    simp only [triples,mem_pairs,List.mem_range]
    exact ⟨by decide,hb,hc,he⟩
  · subst b
    apply List.mem_map.mpr
    refine ⟨(2,a,c,e),?_,rfl⟩
    simp only [triples,mem_pairs,List.mem_range]
    exact ⟨by decide,ha,hc,he⟩
  · subst b
    apply List.mem_map.mpr
    refine ⟨(3,a,c,e),?_,rfl⟩
    simp only [triples,mem_pairs,List.mem_range]
    exact ⟨by decide,ha,hc,he⟩

private theorem cast_mul (a b : Nat) : ((a*b:Nat):Int)=(a:Int)*(b:Int) := rfl

private theorem pair_fst (s : List Nat) (f : Nat → Int) :
    total (fun t : Nat × Nat => f t.1) (pairs s s)=(s.length:Int)*total f s := by
  rw [total_pairs]
  simp only [const_total,total_left]

private theorem pair_snd (s : List Nat) (f : Nat → Int) :
    total (fun t : Nat × Nat => f t.2) (pairs s s)=(s.length:Int)*total f s := by
  rw [total_pairs]
  change total (fun _ : Nat => total f s) s = _
  rw [const_total]

private theorem one (s : List Nat) (f : Nat → Int) :
    total (fun t : Triple => f t.1) (triples s)=(s.length:Int)^2*total f s := by
  unfold triples
  rw [total_pairs]
  simp only [const_total,pairs_length,cast_mul,total_left]
  grind

private theorem two (s : List Nat) (f : Nat → Int) :
    total (fun t : Triple => f t.2.1) (triples s)=(s.length:Int)^2*total f s := by
  unfold triples
  rw [total_pairs]
  change total (fun _ : Nat => total (fun t : Nat × Nat => f t.1) (pairs s s)) s = _
  rw [const_total,pair_fst]
  grind

private theorem three (s : List Nat) (f : Nat → Int) :
    total (fun t : Triple => f t.2.2) (triples s)=(s.length:Int)^2*total f s := by
  unfold triples
  rw [total_pairs]
  change total (fun _ : Nat => total (fun t : Nat × Nat => f t.2) (pairs s s)) s = _
  rw [const_total,pair_snd]
  grind

def charge (f : Nat → Int) (q : Quad) := f q.a+f q.b+f q.c+f q.e

private theorem perTag (s : List Nat) (f : Nat → Int) (tag : Nat) :
    total (fun t : Triple => charge f (decode (tag,t))) (triples s) =
      4*(s.length:Int)^2*total f s := by
  rcases tag with _ | n
  · simp [decode,charge,total_add,one,two,three] <;> grind
  rcases n with _ | n
  · simp [decode,charge,total_add,one,two,three] <;> grind
  rcases n with _ | n
  · simp [decode,charge,total_add,one,two,three] <;> grind
  · have h2 : n+3≠2 := by omega
    simp [decode,charge,h2,total_add,one,two,three] <;> grind

theorem table_charge (s : List Nat) (f : Nat → Int) :
    total (charge f) (table s)=16*(s.length:Int)^2*total f s := by
  unfold table
  rw [WindowEnergyExpansion.total_map,total_pairs]
  simp only [perTag,const_total,List.length_range]
  grind

theorem mass (rows : List Quad) (sites : List Nat) (nd : rows.Nodup)
    (inside : ∀q∈rows,q.a∈sites ∧ q.b∈sites ∧ q.c∈sites ∧ q.e∈sites)
    (common : ∀q∈rows,shared q=true) (w : Nat → Int) :
    total (fun q => ((w q.a)^2+(w q.b)^2)*((w q.c)^2+(w q.e)^2)) rows ≤
      16*(sites.length:Int)^2*total (fun x => (w x)^4) sites := by
  classical
  let f (x : Nat) := (w x)^4
  have pos (x : Nat) : 0≤f x := by
    have eq : f x=((w x)^2)^2 := by unfold f; grind
    rw [eq]
    exact Int.sq_nonneg _
  have chargePos (q : Quad) : 0≤charge f q :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (pos _) (pos _)) (pos _)) (pos _)
  have pt := total_mono rows
    (fun q => ((w q.a)^2+(w q.b)^2)*((w q.c)^2+(w q.e)^2)) (charge f)
    (fun q _ => pair_product (w q.a) (w q.b) (w q.c) (w q.e))
  have cap := OldGapPairBudget.cover_total rows (table sites) nd
    (fun q h => covers sites q (inside q h) (common q h)) (charge f) chargePos
  rw [table_charge] at cap
  exact Int.le_trans pt cap

end Erdos41.SharedQuarticTotal
#print axioms Erdos41.SharedQuarticTotal.table_charge
#print axioms Erdos41.SharedQuarticTotal.mass
