module
prelude
public import FrontierBackwardGreedy

@[expose] public section
namespace Erdos41.FrontierSymmetricCount
open FrontierBackwardGreedy FrontierGreedyGrowth

/-- Unordered pairs and triples with repetition are enumerated by the
positions in the supplied row. Equal sums are allowed in these count lists. -/
def pairs : List Nat → List Nat
  | [] => []
  | a::r => (a::r).map (a+·) ++ pairs r

def triples : List Nat → List Nat
  | [] => []
  | a::r => (pairs (a::r)).map (a+·) ++ triples r

def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => n+1+pairCount n

def tripleCount : Nat → Nat
  | 0 => 0
  | n+1 => pairCount (n+1)+tripleCount n

theorem pairs_length (r : List Nat) : (pairs r).length=pairCount r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [pairs,pairCount,ih]; omega

theorem triples_length (r : List Nat) : (triples r).length=tripleCount r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [triples,tripleCount,ih,pairs_length]

theorem pair_formula (n : Nat) : 2*pairCount n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairCount,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at ih ⊢
    omega

theorem triple_formula (n : Nat) : 6*tripleCount n=n*(n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pair : 2*pairCount (n+1)=(n+1)*(n+2) := pair_formula (n+1)
    have six : 6*pairCount (n+1)=3*((n+1)*(n+2)) := calc
      _=3*(2*pairCount (n+1)) := by omega
      _=_ := congrArg (fun t : Nat => 3*t) pair
    have expand : (n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)) := by
      rw [Nat.mul_add]
      ac_rfl
    change 6*(pairCount (n+1)+tripleCount n)=(n+1)*(n+2)*(n+3)
    rw [Nat.mul_add,ih,expand,six]
    omega

theorem pair_hit {r : List Nat} {a b : Nat} (ha : a∈r) (hb : b∈r) : a+b∈pairs r := by
  induction r with
  | nil => simp at ha
  | cons u r ih =>
    change a+b∈(u::r).map (u+·) ++ pairs r
    apply List.mem_append.mpr
    by_cases ua : a=u
    · exact Or.inl (List.mem_map.mpr ⟨b,hb,by omega⟩)
    by_cases ub : b=u
    · exact Or.inl (List.mem_map.mpr ⟨a,ha,by omega⟩)
    exact Or.inr (ih ((List.mem_cons.mp ha).resolve_left ua) ((List.mem_cons.mp hb).resolve_left ub))

theorem triple_hit {r : List Nat} {a b c : Nat} (ha : a∈r) (hb : b∈r) (hc : c∈r) :
    a+b+c∈triples r := by
  induction r with
  | nil => simp at ha
  | cons u r ih =>
    change a+b+c∈(pairs (u::r)).map (u+·) ++ triples r
    apply List.mem_append.mpr
    by_cases ua : a=u
    · exact Or.inl (List.mem_map.mpr ⟨b+c,pair_hit hb hc,by omega⟩)
    by_cases ub : b=u
    · exact Or.inl (List.mem_map.mpr ⟨a+c,pair_hit ha hc,by omega⟩)
    by_cases uc : c=u
    · exact Or.inl (List.mem_map.mpr ⟨a+b,pair_hit ha hb,by omega⟩)
    exact Or.inr (ih ((List.mem_cons.mp ha).resolve_left ua) ((List.mem_cons.mp hb).resolve_left ub)
      ((List.mem_cons.mp hc).resolve_left uc))

def cover (r : List Nat) : List Nat :=
  (r ++ FrontierForbiddenCount.combine (·-·) (triples r) (pairs r)) ++
    FrontierForbiddenCount.combine (fun a b => (a-b)/2) (triples r) r

private theorem length_product (f : Nat → Nat → Nat) (u v : List Nat) :
    (FrontierForbiddenCount.combine f u v).length=u.length*v.length := by
  induction u with
  | nil => simp [FrontierForbiddenCount.combine]
  | cons a u ih =>
    change ((v.map (f a))++FrontierForbiddenCount.combine f u v).length=(u.length+1)*v.length
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cover_length (r : List Nat) : (cover r).length =
    r.length+tripleCount r.length*(pairCount r.length+r.length) := by
  simp [cover,length_product,triples_length,pairs_length,Nat.mul_add]

theorem cover_hit (r : List Nat) (x : Nat) (h : FirstTwo (fun a => a∈r) x) : x∈cover r := by
  simp only [cover,List.mem_append]
  rcases h with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|⟨a,c,d,e,ha,hc,hd,he,eq⟩
  · apply Or.inl (Or.inr ?_)
    exact List.mem_flatMap.mpr ⟨c+d+e,triple_hit hc hd he,List.mem_map.mpr ⟨a+b,pair_hit ha hb,by change c+d+e-(a+b)=x; omega⟩⟩
  · apply Or.inr
    exact List.mem_flatMap.mpr ⟨c+d+e,triple_hit hc hd he,List.mem_map.mpr ⟨a,ha,by change (c+d+e-a)/2=x; omega⟩⟩

private theorem earlier (n x : Nat) (small : x<value (n+1)) (mem : Member x) : x∈row n := by
  obtain ⟨j,eq⟩ := mem
  apply (mem_prefix n x).mpr
  refine ⟨j,?_,eq⟩
  by_cases le : j≤n
  · exact le
  by_cases same : j=n+1
  · subst j; omega
  have lt := strict (n+1) j (by omega)
  omega

private theorem row_length (n : Nat) : (row n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,ih]

/-- The preceding greedy rows cover every integer below the new point through
an unordered triple and either one old point or an unordered old pair. -/
theorem value_count (n : Nat) : value n≤n+tripleCount n*(pairCount n+n) := by
  cases n with
  | zero => decide
  | succ n =>
    have sub : List.range (value (n+1)) ⊆ cover (row n) := by
      intro x hx
      have small := List.mem_range.mp hx
      by_cases mem : Member x
      · exact List.mem_append_left _ (List.mem_append_left _ (earlier n x small mem))
      · apply cover_hit
        exact firstTwo_mono (P:=fun a => Member a ∧ a<x)
          (fun a h => earlier n a (Nat.lt_trans h.2 small) h.1) ((backward_iff x).mp mem)
    have card := List.nodup_range.length_le_of_subset sub
    simpa only [List.length_range,cover_length,row_length] using card

/-- Explicit leading coefficient 1/12 for the greedy B₃ construction. -/
theorem quintic (n : Nat) : 12*value n≤n^2*(n+1)*(n+2)*(n+3)+12*n := by
  have bound := Nat.mul_le_mul_left 12 (value_count n)
  have a := pair_formula n
  have b := triple_formula n
  have pieces : 2*(pairCount n+n)=n*(n+3) := by
    rw [Nat.mul_add,a]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have product : 12*(tripleCount n*(pairCount n+n)) =
      (6*tripleCount n)*(2*(pairCount n+n)) := by
    change (6*2)*(tripleCount n*(pairCount n+n))=_
    ac_rfl
  rw [Nat.mul_add,product,b,pieces] at bound
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using bound

end Erdos41.FrontierSymmetricCount
#print axioms Erdos41.FrontierSymmetricCount.pair_formula
#print axioms Erdos41.FrontierSymmetricCount.triple_formula
#print axioms Erdos41.FrontierSymmetricCount.value_count
#print axioms Erdos41.FrontierSymmetricCount.quintic

