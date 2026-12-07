module
prelude
public import CnfInterchange
public import CanonicalDigitContexts

@[expose] public section
namespace Erdos41.CnfWordPacking
open CnfInterchange CanonicalDigitContexts DigitExteriorPacking ListTripleBridge

/-- Through the finite horizon, the complete root language has valid canonical
digits and has all represented numerical values in the ordinary parent. -/
def Sound {ν : Type} (G : Grammar ν) (root : ν) (P : Nat → Prop) (base J : Nat) : Prop :=
  ∀ w,Derives G root w → w.length≤J → CanonicalPrefix w ∧ Digits base w ∧ P (value base w)

private theorem prefix_canonical (u z v : List Nat) (can : CanonicalPrefix ((u++z)++v)) :
    CanonicalPrefix u := by
  cases u with
  | nil => trivial
  | cons d t => exact can

private theorem active_exteriors {ν : Type} {G : Grammar ν} {root x : ν} {P : Nat → Prop}
    (B : Unique P) {base J : Nat} (hb : 0<base) (sound : Sound G root P base J)
    (w u v u' v' : List Nat) (dw : Derives G x w) (active : Active G x w)
    (p : Plug G root x w.length u v) (p' : Plug G root x w.length u' v')
    (len : v.length=v'.length)
    (cap : ((u++w)++v).length≤J) (cap' : ((u'++w)++v').length≤J) :
    u=u' ∧ v=v' := by
  obtain ⟨z,dz,zw,different⟩ := active
  have run (a b t : List Nat) (ctx : Plug G root x w.length a b) (dt : Derives G x t)
      (size : t.length=w.length) (maxLen : ((a++w)++b).length≤J) :=
    sound ((a++t)++b) (ctx t dt size) (by
      simpa only [List.length_append,size] using maxLen)
  obtain ⟨cu,du,uw⟩ := run u v w p dw rfl cap
  obtain ⟨cu',du',uw'⟩ := run u' v' w p' dw rfl cap'
  obtain ⟨_,dzAll,uz⟩ := run u v z p dz zw cap
  obtain ⟨_,_,uz'⟩ := run u' v' z p' dz zw cap'
  have extract (a t b : List Nat) (g : Digits base ((a++t)++b)) :
      Digits base a ∧ Digits base t ∧ Digits base b :=
    ⟨fun d hd => g d (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hd)))),
     fun d hd => g d (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hd)))),
     fun d hd => g d (List.mem_append.mpr (Or.inr hd))⟩
  obtain ⟨gu,gw,gv⟩ := extract u w v du
  obtain ⟨gu',_,gv'⟩ := extract u' w v' du'
  have gz := (extract u z v dzAll).2.1
  have differentVal : value base w≠value base z := fun eq =>
    different (eq_of_fixed_length base hb z w gz gw zw eq.symm)
  let M := base^w.length
  let T := base^v.length
  let r : Exterior := encode base (u,v)
  let s : Exterior := encode base (u',v')
  have old₁ : P (outside M T r+value base w*T) := by
    simpa only [insert_value,insertWord,M,T,r] using uw
  have old₂ : P (outside M T r+value base z*T) := by
    simpa only [insert_value,insertWord,zw,M,T,r] using uz
  have old₃ : P (outside M T s+value base w*T) := by
    simpa only [insert_value,insertWord,←len,M,T,s] using uw'
  have old₄ : P (outside M T s+value base z*T) := by
    simpa only [insert_value,insertWord,zw,←len,M,T,s] using uz'
  have tpos : 0<T := Nat.pow_pos hb
  have hit := rectangle B (outside M T r) (outside M T s) (value base w*T) (value base z*T)
    old₁ old₂ old₃ old₄
  have same := hit.resolve_right (fun scaled => differentVal (Nat.eq_of_mul_eq_mul_right tpos scaled))
  have low : r.2<T := bounded base v gv
  have low' : s.2<T := by simpa only [T,len] using bounded base v' gv'
  have codes := exterior_injective M T (Nat.pow_pos hb) tpos low low' same
  exact ⟨eq_of_canonical base hb u u' (prefix_canonical u w v cu) (prefix_canonical u' w v' cu')
      gu gu' (congrArg Prod.fst codes),
    eq_of_fixed_length base hb v v' gv gv' len (congrArg Prod.snd codes)⟩

inductive Key (ν : Type) where
  | initial (size : Nat)
  | terminal (rule : ν × Nat) (suffix : Nat)
  | binary (rule : ν × ν × ν) (left right suffix : Nat)

inductive Describes {ν : Type} (G : Grammar ν) (root : ν) : List Nat → Key ν → Prop where
  | initial {w} : Derives G root w → Rigid G root w → Describes G root w (.initial w.length)
  | terminal {x d u v} : (x,d)∈G.terminal → Active G x [d] →
      Plug G root x 1 u v → Describes G root ((u++[d])++v) (.terminal (x,d) v.length)
  | binary {x y z u l r v} : (x,y,z)∈G.binary → Derives G y l → Derives G z r →
      Rigid G y l → Rigid G z r → Active G x (l++r) → Plug G root x (l++r).length u v →
      Describes G root ((u++(l++r))++v) (.binary (x,y,z) l.length r.length v.length)

theorem described {ν : Type} {G : Grammar ν} {root w} (dw : Derives G root w) :
    ∃ k,Describes G root w k := by
  rcases classify dw with rigid|⟨x,u,z,v,rfl,_,active,stopped,plug⟩
  · exact ⟨_,.initial dw rigid⟩
  · cases stopped with
    | leaf rule => exact ⟨_,.terminal rule active plug⟩
    | join rule dl dr rl rr => exact ⟨_,.binary rule dl dr rl rr active plug⟩

end Erdos41.CnfWordPacking
#print axioms Erdos41.CnfWordPacking.described
