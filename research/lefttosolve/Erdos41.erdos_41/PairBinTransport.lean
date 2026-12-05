module
prelude
public import AllPairShifts
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range

@[expose] public section
namespace Erdos41.PairBinTransport
open UncoloredShift

def value (p : Pair) := p.lo+p.hi
def lag (r : Row) := value r.pos-value r.neg

noncomputable def within : List Pair → List Row
  | [] => []
  | p::ps => ps.map (fun q => Row.mk p q) ++ within ps

private theorem endpoints (ps : List Pair) (r : Row) (hit : r∈within ps) :
    r.pos∈ps ∧ r.neg∈ps := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil hit)
  | cons p ps ih =>
    rcases List.mem_append.mp hit with a|a
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
      exact ⟨.head _,.tail _ hq⟩
    · have e := ih a
      exact ⟨.tail _ e.1,.tail _ e.2⟩

private theorem within_rel (R : Pair → Pair → Prop) (ps : List Pair) (ord : ps.Pairwise R)
    (r : Row) (hit : r∈within ps) : R r.pos r.neg := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil hit)
  | cons p ps ih =>
    rcases List.mem_append.mp hit with a|a
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
      exact (List.pairwise_cons.mp ord).1 q hq
    · exact ih (List.pairwise_cons.mp ord).2 a

private theorem distinct_within (ps : List Pair) (nd : ps.Nodup) : (within ps).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    have rest := (List.nodup_cons.mp nd).2
    apply List.nodup_append.mpr
    refine ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ rest
      intro a b _ _ ne eq
      exact ne (congrArg Row.neg eq)
    · intro r hr s hs eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      subst s
      exact (List.nodup_cons.mp nd).1 (endpoints ps _ hs).1

private theorem distinct_rows (bins : List (List Pair)) (nd : bins.flatten.Nodup) :
    (bins.flatMap within).Nodup := by
  obtain ⟨same,between⟩ := List.pairwise_flatten.mp nd
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b hb => distinct_within b (same b hb),?_⟩
  apply List.Pairwise.imp_of_mem _ between
  intro a b _ _ away r hr s hs eq
  subst s
  exact away r.pos (endpoints a r hr).1 r.pos (endpoints b r hs).1 rfl

private theorem length_bound (xs : List Nat) (f : Nat → List Row) (t : Nat)
    (each : ∀j∈xs,(f j).length≤t) : (xs.flatMap f).length≤xs.length*t := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have head := each j (.head _)
    have tail := ih (fun k hk => each k (.tail _ hk))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem all_lags (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) (H : Nat) (rows : List Row)
    (nd : rows.Nodup)
    (ok : ∀r∈rows,0<lag r ∧ lag r<H ∧ r.valid (fun x => x∈vertices) (lag r)) :
    rows.length≤(H-1)*vertices.length := by
  let groups := fun j : Nat => rows.filter (fun r => lag r == j+1)
  have covered : rows⊆(List.range (H-1)).flatMap groups := by
    intro r hr
    have good := ok r hr
    apply List.mem_flatMap.mpr
    refine ⟨lag r-1,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨hr,?_⟩⟩
    exact beq_iff_eq.mpr (by omega)
  have cap := nd.length_le_of_subset covered
  have sizes : ∀j∈List.range (H-1),(groups j).length≤vertices.length := by
    intro j hj
    apply AllPairShifts.positive_shift_budget vertices uniq (h:=j+1) (by omega) _ (nd.filter _)
    intro r hr
    obtain ⟨member,he⟩ := List.mem_filter.mp hr
    have eq : lag r=j+1 := beq_iff_eq.mp he
    exact eq ▸ (ok r member).2.2
  have total := length_bound (List.range (H-1)) groups vertices.length sizes
  rw [List.length_range] at total
  exact Nat.le_trans cap total

def squareMass : List (List Pair) → Nat
  | [] => 0
  | p::ps => p.length*p.length+squareMass ps

private theorem one_count (ps : List Pair) : ps.length*ps.length=ps.length+2*(within ps).length := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [within,List.length_cons,List.length_append,List.length_map,Nat.add_mul,
      Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem square_count (bins : List (List Pair)) :
    squareMass bins=bins.flatten.length+2*(bins.flatMap within).length := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp only [squareMass,List.flatten_cons,List.length_append,List.flatMap_cons,Nat.mul_add]
    have one := one_count b
    omega

/-- Exact selected-bin square bound for true pair labels of a finite B₃ set.
The pair cells may be arbitrarily positioned and may omit selected labels. -/
theorem square_budget (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) (H : Nat) (bins : List (List Pair))
    (nd : bins.flatten.Nodup)
    (supported : ∀b∈bins,∀p∈b,p.valid (fun x => x∈vertices))
    (ordered : ∀b∈bins,b.Pairwise (fun p q => value q<value p ∧ value p<value q+H)) :
    squareMass bins≤bins.flatten.length+2*((H-1)*vertices.length) := by
  have cap := all_lags vertices uniq H (bins.flatMap within) (distinct_rows bins nd) (by
    intro r hr
    obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp hr
    have ⟨p,q⟩ := endpoints b r hit
    have ⟨gt,small⟩ := within_rel _ b (ordered b hb) r hit
    have vp := supported b hb _ p
    have vq := supported b hb _ q
    refine ⟨?_,?_,vp,vq,?_⟩
    all_goals unfold lag; unfold value at *; omega)
  rw [square_count]
  omega

end Erdos41.PairBinTransport
#print axioms Erdos41.PairBinTransport.square_budget
