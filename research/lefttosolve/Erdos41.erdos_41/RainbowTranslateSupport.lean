module
prelude
public import RainbowPairCodegree
public import RainbowIncidenceExpansion

@[expose] public section
namespace Erdos41.RainbowTranslateSupport
open IntegerHistogram RainbowPairCodegree RainbowIncidenceExpansion

def translated (qs : List Nat) (u : Nat) := qs.map (fun q => u+q)
def atSite (qs : List Nat) (u t : Nat) : Bool := decide (t∈translated qs u)
def indicator (qs : List Nat) (u t : Nat) : Int := if atSite qs u t then 1 else 0
def common (qs cols : List Nat) (u v : Nat) :=
  cols.filter fun t => atSite qs u t && atSite qs v t

private theorem indicator_count (f : Nat → Bool) (cols : List Nat) :
    total (fun t => if f t then (1:Int) else 0) cols=((cols.filter f).length:Int) := by
  induction cols with
  | nil => rfl
  | cons a xs ih =>
    rcases Decidable.em (f a=true) with eq|ne
    · simp [total,List.filter_cons_of_pos eq,eq,ih,Int.add_comm]
    · simp [total,List.filter_cons_of_neg ne,ne,ih]

private theorem gram_count (qs cols : List Nat) (u v : Nat) :
    gram cols (indicator qs) u v=((common qs cols u v).length:Int) := by
  induction cols with
  | nil => rfl
  | cons t ts ih =>
    change indicator qs u t*indicator qs v t+gram ts (indicator qs) u v=_
    rw [ih]
    cases h : atSite qs u t <;> cases h' : atSite qs v t <;>
      simp [indicator,common,h,h',Int.add_comm]

private theorem mass_count (qs cols : List Nat) (u : Nat)
    (nq : qs.Nodup) (nc : cols.Nodup) (inside : translated qs u ⊆ cols) :
    total (indicator qs u) cols=(qs.length:Int) := by
  have k := indicator_count (atSite qs u) cols
  have nq' : (translated qs u).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun _ eq => by omega) nq
  have filtered := List.Nodup.sublist (List.filter_sublist (p:=atSite qs u) (l:=cols)) nc
  have left : cols.filter (atSite qs u) ⊆ translated qs u :=
    fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2
  have right : translated qs u ⊆ cols.filter (atSite qs u) := by
    intro t ht
    exact List.mem_filter.mpr ⟨inside ht,decide_eq_true ht⟩
  have eq := Nat.le_antisymm (filtered.length_le_of_subset left) (nq'.length_le_of_subset right)
  change total (fun t => if atSite qs u t then (1:Int) else 0) cols=_
  simpa only [eq,translated,List.length_map] using k

/-- The two sums in a row of either colour pair and their actual integer labels. -/
structure Encoded (P : Nat → Prop) (colour : Nat → Nat) (i j x y q : Nat) : Prop where
  left_mem : P x
  right_mem : P y
  left_colour : colour x=i
  right_colour : colour y=j
  sum_eq : x+y=q

private theorem decoded {qs : List Nat} {u t : Nat} (h : atSite qs u t=true) :
    t-u∈qs ∧ u+(t-u)=t := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (of_decide_eq_true h)
  have eq : t-u=q := by omega
  exact ⟨eq ▸ hq,by omega⟩

theorem intersection (P : Nat → Prop) (unique : ListTripleBridge.Unique P) (colour : Nat → Nat)
    (qs cols sites : List Nat) (u v : Nat) (nd : cols.Nodup) (diff : u≠v)
    (l₁ l₂ h₁ h₂ : Nat → Nat)
    (oldU : Encoded P colour 0 0 (l₁ u) (l₂ u) u)
    (oldV : Encoded P colour 0 0 (l₁ v) (l₂ v) v)
    (high : ∀q∈qs,Encoded P colour 1 2 (h₁ q) (h₂ q) q)
    (cover : ∀q∈qs,h₁ q∈sites) : (common qs cols u v).length≤sites.length := by
  let keep := common qs cols u v
  let recd (t : Nat) : Record := ⟨h₁ (t-u),h₂ (t-u),h₁ (t-v),h₂ (t-v)⟩
  let first (x : Nat) : Bool := decide (colour x=1)
  have data (t : Nat) (ht : t∈keep) :
      (t-u∈qs ∧ u+(t-u)=t) ∧ (t-v∈qs ∧ v+(t-v)=t) := by
    have cab := (List.mem_filter.mp ht).2
    change (atSite qs u t && atSite qs v t)=true at cab
    simp only [Bool.and_eq_true] at cab
    obtain ⟨ha,hb⟩ := cab
    exact ⟨decoded ha,decoded hb⟩
  have ndK : keep.Nodup := List.Nodup.sublist List.filter_sublist nd
  have records : (keep.map recd).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ndK
    intro t z ht hz ne same
    have ha := congrArg Record.a same
    have hb := congrArg Record.b same
    change h₁ (t-u)=h₁ (z-u) at ha
    change h₂ (t-u)=h₂ (z-u) at hb
    have dt := (data t ht).1
    have dz := (data z hz).1
    have et := (high _ dt.1).sum_eq
    have ez := (high _ dz.1).sum_eq
    omega
  apply Nat.le_trans (Nat.le_of_eq (List.length_map (f:=recd) (as:=keep)).symm)
  apply RainbowPairCodegree.degree unique first (keep.map recd) sites ((v:Int)-u) records
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨dt,dv⟩ := data t ht
    have x := high _ dt.1
    have y := high _ dv.1
    have same : (h₁ (t-u):Int)+h₂ (t-u)-h₁ (t-v)-h₂ (t-v)=(v:Int)-u := by
      have h := x.sum_eq
      have k := y.sum_eq
      omega
    refine ⟨⟨x.left_mem,x.right_mem,y.left_mem,y.right_mem⟩,?_,?_,same⟩
    · simp [Coloured,first,recd,x.left_colour,x.right_colour,y.left_colour,y.right_colour]
    · intro eq
      change h₂ (t-u)=h₂ (t-v) at eq
      have notL : h₁ (t-v)≠l₁ u := by
        intro he
        have bad := y.left_colour.symm.trans ((congrArg colour he).trans oldU.left_colour)
        contradiction
      have notR : h₁ (t-v)≠l₂ u := by
        intro he
        have bad := y.left_colour.symm.trans ((congrArg colour he).trans oldU.right_colour)
        contradiction
      have als := excludes_vertex_difference unique oldV.left_mem oldV.right_mem oldU.left_mem
        oldU.right_mem y.left_mem x.left_mem notL notR (by
          have a := oldU.sum_eq
          have b := oldV.sum_eq
          omega)
      omega
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact cover _ (data t ht).1.1

/-- The sumset bound with all overlap and incidence hypotheses discharged from
ordinary B3 and the old/high pair decoders. -/
theorem support (P : Nat → Prop) (unique : ListTripleBridge.Unique P) (colour : Nat → Nat)
    (old qs cols sites : List Nat) (no : old.Nodup) (nq : qs.Nodup) (nc : cols.Nodup)
    (l₁ l₂ h₁ h₂ : Nat → Nat)
    (low : ∀u∈old,Encoded P colour 0 0 (l₁ u) (l₂ u) u)
    (high : ∀q∈qs,Encoded P colour 1 2 (h₁ q) (h₂ q) q)
    (cover : ∀q∈qs,h₁ q∈sites) (attained : ∀u∈old,translated qs u ⊆ cols) :
    ((old.length:Int)*qs.length)^2 ≤
      (cols.length:Int)*(old.length*((old.length:Int)*sites.length+(qs.length-sites.length:Int))) := by
  apply RainbowIncidenceExpansion.support old cols (indicator qs) _ _ no
  · intro u hu
    exact mass_count qs cols u nq nc (attained u hu)
  · intro u hu
    rw [gram_count]
    have h := mass_count qs cols u nq nc (attained u hu)
    have k := indicator_count (atSite qs u) cols
    change total (fun t => if atSite qs u t then (1:Int) else 0) cols=_ at h
    simp only [common,Bool.and_self]
    exact Int.le_of_eq (k.symm.trans h)
  · intro u hu v hv diff
    rw [gram_count]
    exact Int.ofNat_le.mpr (intersection P unique colour qs cols sites u v nc diff
      l₁ l₂ h₁ h₂ (low _ hu) (low _ hv) high cover)

end Erdos41.RainbowTranslateSupport
#print axioms Erdos41.RainbowTranslateSupport.intersection
#print axioms Erdos41.RainbowTranslateSupport.support

