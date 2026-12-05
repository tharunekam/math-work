module
prelude
public import ListTripleBridge
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Pairwise
public import Init.Omega

@[expose] public section
namespace Erdos41.PrefixPairCapacity

structure Pair where
  first : Nat
  second : Nat

def Pair.sum (r : Pair) := r.first + r.second

private theorem support (A : Nat → Prop) {a b c : Nat}
    (ha : A a) (hb : A b) (hc : A c) :
    ∀ v, v ∈ [a,b,c] → A v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

private theorem unique_sorted (A : Nat → Prop) (hA : ListTripleBridge.Unique A)
    {p q x y u v : Nat} (hp : A p) (hx : A x) (hy : A y)
    (hq : A q) (hu : A u) (hv : A v)
    (hpx : p ≤ x) (hxy : x ≤ y) (hqu : q ≤ u) (huv : u ≤ v)
    (he : p+(x+y)=q+(u+v)) : p=q ∧ x=u ∧ y=v := by
  have same : [p,x,y].Perm [q,u,v] :=
    hA _ _ (support _ hp hx hy) (support _ hq hu hv) rfl rfl
      (by simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using he)
  have pl := same.mem_iff.mp (show p ∈ [p,x,y] by simp)
  have qr := same.mem_iff.mpr (show q ∈ [q,u,v] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pl qr
  have pq : p=q := by omega
  subst q
  have tails := same.cons_inv
  have xl := tails.mem_iff.mp (show x ∈ [x,y] by simp)
  have ur := tails.mem_iff.mpr (show u ∈ [u,v] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at xl ur
  exact ⟨rfl,by omega,by omega⟩

/-- An old prefix of width H reduces the capacity of every width-d window of
outer pair sums. The outer summands may be equal. -/
theorem local_pair_capacity (A : Nat → Prop) (hA : ListTripleBridge.Unique A)
    (old : List Nat) (pairs : List Pair) (L d H : Nat)
    (oldDistinct : old.Nodup) (pairDistinct : pairs.Nodup)
    (oldSupport : ∀ p ∈ old, A p ∧ p ≤ H)
    (pairSupport : ∀ r ∈ pairs, A r.first ∧ A r.second ∧ r.first ≤ r.second)
    (separated : ∀ p ∈ old, ∀ r ∈ pairs, p ≤ r.first)
    (localized : ∀ r ∈ pairs, L ≤ r.sum ∧ r.sum ≤ L+d) :
    old.length * pairs.length ≤ d+H+1 := by
  let code (p : Nat) (r : Pair) := p+r.sum-L
  have uniqueCode {p q : Nat} {r s : Pair} (hp : p ∈ old) (hq : q ∈ old)
      (hr : r ∈ pairs) (hs : s ∈ pairs) (he : code p r = code q s) :
      p=q ∧ r=s := by
    obtain ⟨x,y⟩ := r
    obtain ⟨u,v⟩ := s
    have ⟨ha,hb,hab⟩ := pairSupport _ hr
    have ⟨hc,hd,hcd⟩ := pairSupport _ hs
    have lo1 := (localized _ hr).1
    have lo2 := (localized _ hs).1
    change L ≤ x+y at lo1
    change L ≤ u+v at lo2
    change p+(x+y)-L=q+(u+v)-L at he
    obtain ⟨pq,xu,yv⟩ := unique_sorted A hA (oldSupport _ hp).1 ha hb
      (oldSupport _ hq).1 hc hd (separated _ hp _ hr) hab (separated _ hq _ hs) hcd
      (show p+(x+y)=q+(u+v) by omega)
    exact ⟨pq,by cases xu; cases yv; rfl⟩
  let codes (p : Nat) := pairs.map (code p)
  have distinctCodes : (old.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ pairDistinct
      intro r s hr hs hrs he
      exact hrs (uniqueCode hp hp hr hs he).2
    · apply List.Pairwise.imp_of_mem _ oldDistinct
      intro p q hp hq hpq m hm n hn he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
      exact hpq (uniqueCode hp hq hr hs he).1
  have covered : (old.flatMap codes) ⊆ List.range (d+H+1) := by
    intro n hn
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have bh := (oldSupport _ hp).2
    have br := (localized _ hr).2
    apply List.mem_range.mpr
    change p+r.sum-L < d+H+1
    omega
  have size (ps : List Nat) : (ps.flatMap codes).length = ps.length*pairs.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, codes, List.length_map,
        List.length_cons, Nat.succ_mul] at ih ⊢
      omega
  simpa only [size, List.length_range] using distinctCodes.length_le_of_subset covered

end Erdos41.PrefixPairCapacity
#print axioms Erdos41.PrefixPairCapacity.local_pair_capacity
