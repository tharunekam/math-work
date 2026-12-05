module
prelude
public import HarmonicSignedRows
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega

@[expose] public section
namespace Erdos41.PrefixDifferenceSpectrum
open HarmonicSignedRows

/-- A nonzero shift is witnessed by two elements strictly after the prefix.
Either order of their difference is allowed. -/
def Shift (P : Nat → Prop) (stop : Nat) (d : Int) : Prop :=
  d=0 ∨ ∃ u v : Nat, P u ∧ P v ∧ stop<u ∧ stop<v ∧ u≠v ∧ d=(u:Int)-v

private theorem support (P : Nat → Prop) {x u v : Nat} (hx : P x) (hu : P u)
    (hv : P v) : ∀ n, n∈[x,u,v] → P n := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;> assumption

private theorem miss_prefix (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {x y u v stop : Nat} (hx : P x) (hy : P y) (hu : P u) (hv : P v)
    (hyb : y≤stop) (hub : stop<u) (hne : u≠v) :
    (x:Int)+((u:Int)-v)≠y := by
  intro he
  have perm : [x,u,v].Perm [y,v,v] :=
    hP _ _ (support _ hx hu hv) (support _ hy hv hv) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hm := perm.mem_iff.mp (show u∈[x,u,v] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

/-- The entire two-sided difference spectrum of the tail, including zero,
has disjoint translates indexed by the old elements. -/
theorem unique_translate (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {x y stop : Nat} {d e : Int} (hx : P x) (hy : P y)
    (hxb : x≤stop) (hyb : y≤stop) (hd : Shift P stop d) (he : Shift P stop e)
    (eqv : (x:Int)+d=(y:Int)+e) : x=y ∧ d=e := by
  rcases hd with rfl | ⟨u,v,hu,hv,hub,hvb,huv,rfl⟩
  · rcases he with rfl | ⟨p,q,hp,hq,hpb,_,hpq,rfl⟩
    · exact ⟨by omega,rfl⟩
    · exact False.elim (miss_prefix P hP hy hx hp hq hxb hpb hpq (by omega))
  · rcases he with rfl | ⟨p,q,hp,hq,hpb,hqb,hpq,rfl⟩
    · exact False.elim (miss_prefix P hP hx hy hu hv hyb hub huv (by omega))
    · have same := all_orientations_injective P hP ⟨x,u,v⟩ ⟨y,p,q⟩
          ⟨hx,hu,hv,show x≤u by omega,show v≠x by omega,show v≠u by omega⟩
          ⟨hy,hp,hq,show y≤p by omega,show q≠y by omega,show q≠p by omega⟩ (by
            change (x:Int)+u-v=(y:Int)+p-q
            omega)
      have xy := congrArg Row.a same
      change x=y at xy
      exact ⟨xy,by omega⟩

/-- A width-W old block and arbitrary tail shifts in [-H,H] spend a common
interval of W+2H+1 sites. The statement permits shifted old blocks. -/
theorem two_sided_capacity (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (old : List Nat) (ds : List Int) (L W H : Nat)
    (od : old.Nodup) (dd : ds.Nodup)
    (os : ∀ x ∈ old, P x ∧ L≤x ∧ x≤L+W)
    (ss : ∀ d ∈ ds, Shift P (L+W) d ∧ -(H:Int)≤d ∧ d≤H) :
    old.length*ds.length≤W+2*H+1 := by
  let code (x : Nat) (d : Int) := ((x:Int)+d+H-L).toNat
  let codes (x : Nat) := ds.map (code x)
  have key {x y : Nat} {d e : Int} (hx : x∈old) (hy : y∈old)
      (hd : d∈ds) (he : e∈ds) (hc : code x d=code y e) : x=y ∧ d=e := by
    obtain ⟨px,lo,hi⟩ := os _ hx
    obtain ⟨py,lo',hi'⟩ := os _ hy
    obtain ⟨sd,ld,_⟩ := ss _ hd
    obtain ⟨se,le,_⟩ := ss _ he
    change ((x:Int)+d+H-L).toNat=((y:Int)+e+H-L).toNat at hc
    exact unique_translate P hP px py hi hi' sd se (by omega)
  have nd : (old.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x hx
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ dd
      intro d e hd he hde heq
      exact hde (key hx hx hd he heq).2
    · apply List.Pairwise.imp_of_mem _ od
      intro x y hx hy hxy m hm n hn heq
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
      exact hxy (key hx hy hd he heq).1
  have covered : old.flatMap codes ⊆ List.range (W+2*H+1) := by
    intro n hn
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,lo,hi⟩ := os _ hx
    obtain ⟨_,ld,ud⟩ := ss _ hd
    apply List.mem_range.mpr
    change ((x:Int)+d+H-L).toNat<W+2*H+1
    omega
  have size (xs : List Nat) : (xs.flatMap codes).length=xs.length*ds.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.flatMap_cons,List.length_append,codes,List.length_map,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [size,List.length_range] using nd.length_le_of_subset covered

end Erdos41.PrefixDifferenceSpectrum
#print axioms Erdos41.PrefixDifferenceSpectrum.unique_translate
#print axioms Erdos41.PrefixDifferenceSpectrum.two_sided_capacity
