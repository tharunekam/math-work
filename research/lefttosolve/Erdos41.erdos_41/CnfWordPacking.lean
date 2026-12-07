module
prelude
public import Init.Data.List.Nat.Range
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

theorem same_word {ν : Type} {G : Grammar ν} {root : ν} {P : Nat → Prop} (B : Unique P)
    {base J : Nat} (hb : 0<base) (sound : Sound G root P base J)
    {w w' : List Nat} {k k' : Key ν} (a : Describes G root w k) (b : Describes G root w' k')
    (equal : k=k') (cap : w.length≤J) (cap' : w'.length≤J) : w=w' := by
  cases a with
  | @initial w dw rigid =>
    cases b with
    | @initial w' dw' _ =>
      exact (rigid w' dw' (Key.initial.inj equal).symm).symm
    | terminal => cases equal
    | binary => cases equal
  | @terminal x d u v rule active plug =>
    cases b with
    | initial => cases equal
    | binary => cases equal
    | @terminal x' d' u' v' _ _ plug' =>
      obtain ⟨key,len⟩ := Key.terminal.inj equal
      have ex : x=x' := congrArg Prod.fst key
      have ed : d=d' := congrArg Prod.snd key
      subst x'
      subst d'
      obtain ⟨eu,ev⟩ := active_exteriors B hb sound [d] u v u' v' (.leaf rule) active
        plug plug' len cap cap'
      rw [eu,ev]
  | @binary x y z u l r v rule dl dr rl rr active plug =>
    cases b with
    | initial => cases equal
    | terminal => cases equal
    | @binary x' y' z' u' l' r' v' _ dl' dr' _ _ _ plug' =>
      obtain ⟨key,ll,lr,lv⟩ := Key.binary.inj equal
      have ex : x=x' := congrArg Prod.fst key
      have ey : y=y' := congrArg (fun p : ν × ν × ν => p.2.1) key
      have ez : z=z' := congrArg (fun p : ν × ν × ν => p.2.2) key
      subst x'
      subst y'
      subst z'
      have el := rl l' dl' ll.symm
      have er := rr r' dr' lr.symm
      subst l'
      subst r'
      obtain ⟨eu,ev⟩ := active_exteriors B hb sound (l++r) u v u' v' (.join rule dl dr) active
        plug plug' lv cap cap'
      rw [eu,ev]

def keyList {ν : Type} (G : Grammar ν) (J : Nat) : List (Key ν) :=
  let sizes := List.range (J+1)
  (sizes.map Key.initial ++ G.terminal.flatMap (fun p => sizes.map (Key.terminal p))) ++
    G.binary.flatMap (fun p => sizes.flatMap (fun l => sizes.flatMap (fun r => sizes.map (Key.binary p l r))))

private theorem uniform_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (each : ∀ x,(f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons,List.length_append,each,ih,List.length_cons,Nat.succ_mul]
    omega

theorem key_count {ν : Type} (G : Grammar ν) (J : Nat) : (keyList G J).length =
    (J+1)+G.terminal.length*(J+1)+G.binary.length*((J+1)*((J+1)*(J+1))) := by
  let sizes := List.range (J+1)
  have len : sizes.length=J+1 := List.length_range
  have term := uniform_length G.terminal (fun p => sizes.map (Key.terminal p)) (J+1)
    (fun p => (List.length_map (f:=Key.terminal p)).trans len)
  have inner (p : ν × ν × ν) (l : Nat) := uniform_length sizes
    (fun r => sizes.map (Key.binary p l r)) (J+1)
    (fun r => (List.length_map (f:=Key.binary p l r)).trans len)
  have middle (p : ν × ν × ν) := uniform_length sizes
    (fun l => sizes.flatMap (fun r => sizes.map (Key.binary p l r))) ((J+1)*(J+1))
    (fun l => by rw [inner p l,len])
  have binary := uniform_length G.binary
    (fun p => sizes.flatMap (fun l => sizes.flatMap (fun r => sizes.map (Key.binary p l r))))
    ((J+1)*((J+1)*(J+1))) (fun p => by rw [middle p,len])
  change ((sizes.map Key.initial ++ G.terminal.flatMap (fun p => sizes.map (Key.terminal p))) ++
    G.binary.flatMap (fun p => sizes.flatMap (fun l => sizes.flatMap (fun r => sizes.map (Key.binary p l r))))).length=_
  rw [List.length_append,List.length_append,List.length_map,len,term,binary]

private theorem in_keyList {ν : Type} {G : Grammar ν} {root w k} (ticket : Describes G root w k)
    (J : Nat) (cap : w.length≤J) : k∈keyList G J := by
  simp only [keyList,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
  cases ticket with
  | @initial w _ _ => exact Or.inl (Or.inl ⟨w.length,by omega,rfl⟩)
  | @terminal x d u v rule _ _ =>
    simp only [List.length_append,List.length_cons,List.length_nil] at cap
    exact Or.inl (Or.inr ⟨(x,d),rule,v.length,by omega,rfl⟩)
  | @binary x y z u l r v rule _ _ _ _ _ _ =>
    simp only [List.length_append] at cap
    exact Or.inr ⟨(x,y,z),rule,l.length,by omega,r.length,by omega,v.length,by omega,rfl⟩

/-- Uniform finite bound for a real Chomsky-normal-form grammar through J digits.
The three size indices are bounded independently to keep the arithmetic elementary. -/
theorem word_count {ν : Type} {G : Grammar ν} {root : ν} {P : Nat → Prop} (B : Unique P)
    {base J : Nat} (hb : 0<base) (sound : Sound G root P base J)
    (words : List (List Nat)) (clean : words.Nodup)
    (old : ∀ w∈words,Derives G root w ∧ w.length≤J) :
    words.length≤(J+1)+G.terminal.length*(J+1)+G.binary.length*((J+1)*((J+1)*(J+1))) := by
  classical
  let label (w : List Nat) := if h : ∃ k,Describes G root w k then h.choose else Key.initial 0
  have labeled (w : List Nat) (hw : w∈words) : Describes G root w (label w) := by
    have h := described (old w hw).1
    simpa only [label,dif_pos h] using h.choose_spec
  have injective : (words.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ clean
    intro a b ha hb' ne equal
    exact ne (same_word B hb sound (labeled a ha) (labeled b hb') equal (old a ha).2 (old b hb').2)
  have subset : words.map label ⊆ keyList G J := by
    intro k hk
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
    exact in_keyList (labeled w hw) J (old w hw).2
  simpa only [List.length_map,key_count] using injective.length_le_of_subset subset

end Erdos41.CnfWordPacking
#print axioms Erdos41.CnfWordPacking.described
#print axioms Erdos41.CnfWordPacking.same_word
#print axioms Erdos41.CnfWordPacking.key_count
#print axioms Erdos41.CnfWordPacking.word_count
