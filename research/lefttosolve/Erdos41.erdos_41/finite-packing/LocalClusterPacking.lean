module
prelude
public import HarmonicSignedRows
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Omega

@[expose] public section
namespace Erdos41.LocalClusterPacking

abbrev Pair := Nat × Nat

def pairs : List Nat → List Pair
  | [] => []
  | a::s => s.map (fun b => (a,b)) ++ pairs s

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n+triangle n

theorem length_pairs (s : List Nat) : (pairs s).length=triangle s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [pairs,triangle,ih]

private theorem pair_support (s : List Nat) (inc : s.Pairwise (·<·))
    (p : Pair) (mem : p∈pairs s) : p.1∈s ∧ p.2∈s ∧ p.1<p.2 := by
  induction s with
  | nil => simp [pairs] at mem
  | cons a s ih =>
    obtain ⟨above,hi⟩ := List.pairwise_cons.mp inc
    rcases List.mem_append.mp mem with ha|rest
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨by simp, by simp [hb], above b hb⟩
    · obtain ⟨ht,hu,lt⟩ := ih hi rest
      exact ⟨by simp [ht],by simp [hu],lt⟩

private theorem pairs_nodup (s : List Nat) (inc : s.Pairwise (·<·)) : (pairs s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    obtain ⟨above,hi⟩ := List.pairwise_cons.mp inc
    apply List.pairwise_append.mpr
    constructor
    · apply List.pairwise_map.mpr
      exact hi.imp (fun {x y} lt eq => by have := congrArg Prod.snd eq; omega)
    constructor
    · exact ih hi
    · intro p hp q hq eq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      have first := (pair_support s hi q hq).1
      have lt := above q.1 first
      have same := congrArg Prod.fst eq
      dsimp at same
      omega

/-- The total choose-two count of disjoint short clusters, multiplied by
the number of low anchors, is at most L+H. Blocks need only be disjoint
as sets; the order of the blocks is immaterial. -/
theorem pack (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (low : List Nat) (boxes : List (List Nat)) (L H : Nat)
    (nd : low.Nodup) (lo : ∀ a∈low, P a ∧ a≤L)
    (inc : ∀ s∈boxes, s.Pairwise (·<·))
    (disj : boxes.Pairwise (fun u v => ∀ a∈u, a∈v → False))
    (entries : ∀ s∈boxes, ∀ a∈s, P a ∧ L<a)
    (width : ∀ s∈boxes, ∀ a∈s, ∀ b∈s, b≤a+H) :
    low.length*(boxes.map (fun s => triangle s.length)).sum ≤ L+H := by
  let ps := boxes.flatMap pairs
  have pd : ps.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro s hs; exact pairs_nodup s (inc s hs)
    · apply List.Pairwise.imp_of_mem _ disj
      intro s t hs ht sep p hp q hq eq
      have a := (pair_support s (inc s hs) p hp).1
      have b := (pair_support t (inc t ht) q hq).1
      exact sep p.1 a (eq ▸ b)
  have legal (p : Pair) (hp : p∈ps) : P p.1 ∧ P p.2 ∧ L<p.1 ∧ p.1<p.2 ∧ p.2≤p.1+H := by
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hp
    have ⟨a,b,lt⟩ := pair_support s (inc s hs) p hm
    exact ⟨(entries s hs p.1 a).1,(entries s hs p.2 b).1,
           (entries s hs p.1 a).2,lt,width s hs p.1 a p.2 b⟩
  let code (p : Pair) (a : Nat) := a+p.2-p.1-1
  let codes (p : Pair) := low.map (code p)
  have unique (p q : Pair) (hp : p∈ps) (hq : q∈ps) (a b : Nat)
      (ha : a∈low) (hb : b∈low) (eq : code p a=code q b) : p=q ∧ a=b := by
    obtain ⟨ap,aa⟩ := lo a ha
    obtain ⟨bp,bb⟩ := lo b hb
    obtain ⟨py,pz,lpy,pyz,_⟩ := legal p hp
    obtain ⟨qy,qz,lqy,qyz,_⟩ := legal q hq
    let r : HarmonicSignedRows.Row := ⟨a,p.2,p.1⟩
    let s : HarmonicSignedRows.Row := ⟨b,q.2,q.1⟩
    have hr : r.valid P := ⟨ap,pz,py,by dsimp [r]; omega,by dsimp [r]; omega,by dsimp [r]; omega⟩
    have hs : s.valid P := ⟨bp,qz,qy,by dsimp [s]; omega,by dsimp [s]; omega,by dsimp [s]; omega⟩
    have vs : r.value=s.value := by
      dsimp [code] at eq
      dsimp [r,s,HarmonicSignedRows.Row.value]
      omega
    have e := HarmonicSignedRows.all_orientations_injective P uniq r s hr hs vs
    exact ⟨Prod.ext (congrArg HarmonicSignedRows.Row.c e) (congrArg HarmonicSignedRows.Row.b e),
           congrArg HarmonicSignedRows.Row.a e⟩
  have noc : (ps.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro a b ha hb ne eq
      exact ne (unique p p hp hp a b ha hb eq).2
    · apply List.Pairwise.imp_of_mem _ pd
      intro p q hp hq ne u hu v hv eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact ne (unique p q hp hq a b ha hb eq).1
  have covered : ps.flatMap codes ⊆ List.range (L+H) := by
    intro u hu
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have ash := (lo a ha).2
    have ⟨_,_,_,lt,w⟩ := legal p hp
    apply List.mem_range.mpr
    dsimp [code]
    omega
  have clen (qs : List Pair) : (qs.flatMap codes).length=low.length*qs.length := by
    induction qs with
    | nil => simp
    | cons x xs ih => simp [codes,ih,Nat.mul_succ,Nat.add_comm]
  have plen : ps.length=(boxes.map (fun s => triangle s.length)).sum := by
    simp only [ps,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact length_pairs t
  have out := noc.length_le_of_subset covered
  simpa only [clen,plen,List.length_range] using out


theorem twice_triangle_add (n : Nat) : 2*triangle n+n=n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2*(n+triangle n)+(n+1)=(n+1)*(n+1)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem square_excess_le (n : Nat) : (n-1)^2≤2*triangle n := by
  cases n with
  | zero => decide
  | succ k =>
    have ht := twice_triangle_add (k+1)
    change k^2 ≤ 2*triangle (k+1)
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
    omega

private theorem squares_sum (bs : List (List Nat)) :
    (bs.map (fun s => (s.length-1)^2)).sum ≤ 2*(bs.map (fun s => triangle s.length)).sum := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (square_excess_le a.length) ih

theorem square_packing (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (low : List Nat) (boxes : List (List Nat)) (L H : Nat)
    (nd : low.Nodup) (lo : ∀ a∈low, P a ∧ a≤L)
    (inc : ∀ s∈boxes, s.Pairwise (·<·))
    (disj : boxes.Pairwise (fun u v => ∀ a∈u, a∈v → False))
    (entries : ∀ s∈boxes, ∀ a∈s, P a ∧ L<a)
    (width : ∀ s∈boxes, ∀ a∈s, ∀ b∈s, b≤a+H) :
    low.length*(boxes.map (fun s => (s.length-1)^2)).sum ≤ 2*(L+H) := by
  have count := pack P uniq low boxes L H nd lo inc disj entries width
  calc
    _ ≤ low.length*(2*(boxes.map (fun s => triangle s.length)).sum) :=
      Nat.mul_le_mul_left _ (squares_sum boxes)
    _ = 2*(low.length*(boxes.map (fun s => triangle s.length)).sum) := Nat.mul_left_comm ..
    _ ≤ 2*(L+H) := Nat.mul_le_mul_left 2 count

end Erdos41.LocalClusterPacking
#print axioms Erdos41.LocalClusterPacking.pack
#print axioms Erdos41.LocalClusterPacking.square_packing
