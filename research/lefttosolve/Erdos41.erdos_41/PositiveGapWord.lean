module
prelude
public import PositiveGapFingerprint
public import Init.Data.List.Pairwise
public import Init.Classical
public import Init.ByCases
public import Init.Omega

@[expose] public section
namespace Erdos41.PositiveGapWord

abbrev Edge := Nat × Nat

def HasPath (edges : List Edge) : Prop :=
  ∃a b c d : Nat, (a,b)∈edges ∧ (a,c)∈edges ∧ (d,b)∈edges ∧ b≠c ∧ a≠d

/-- A bipartite word with more edges than vertices has a three-edge path. -/
theorem path (sites : List Nat) (edges : List Edge) (distinct : edges.Nodup)
    (covered : ∀e∈edges,e.1∈sites ∧ e.2∈sites) (many : 2*sites.length<edges.length) :
    HasPath edges := by
  classical
  apply Classical.byContradiction
  intro no
  let leaf (e : Edge) := ∀x∈edges,x.1=e.1 → x.2=e.2
  let code (e : Edge) := if leaf e then 2*e.1 else 2*e.2+1
  have right (e y : Edge) (he : e∈edges) (hl : ¬ leaf e) (hy : y∈edges)
      (same : y.2=e.2) : y.1=e.1 := by
    apply Classical.byContradiction
    intro dy
    apply hl
    intro x hx ax
    apply Classical.byContradiction
    intro dx
    apply no
    refine ⟨e.1,e.2,x.2,y.1,he,?_,?_,by omega,by omega⟩
    · rw [←ax]; exact hx
    · rw [←same]; exact hy
  have inj (e y : Edge) (he : e∈edges) (hy : y∈edges) (same : code e=code y) : e=y := by
    by_cases el : leaf e
    · by_cases yl : leaf y
      · simp only [code,if_pos el,if_pos yl] at same
        have h : y.1=e.1 := by omega
        exact Prod.ext h.symm (el y hy h).symm
      · simp only [code,if_pos el,if_neg yl] at same
        omega
    · by_cases yl : leaf y
      · simp only [code,if_neg el,if_pos yl] at same
        omega
      · simp only [code,if_neg el,if_neg yl] at same
        have h : y.2=e.2 := by omega
        exact Prod.ext (right e y he el hy h).symm h.symm
  have nd : (edges.map code).Nodup := by
    apply List.pairwise_map.mpr
    exact distinct.imp_of_mem (fun he hy ne same => ne (inj _ _ he hy same))
  let tags := sites.map (fun x => 2*x) ++ sites.map (fun x => 2*x+1)
  have inTags : (edges.map code) ⊆ tags := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    by_cases h : leaf e
    · simp only [code,if_pos h,tags,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨e.1,(covered e he).1,rfl⟩)
    · simp only [code,if_neg h,tags,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨e.2,(covered e he).2,rfl⟩)
  have len := nd.length_le_of_subset inTags
  simp only [tags,List.length_append,List.length_map] at len
  omega

def Occurs (P : Nat → Prop) (offset : Int) : Prop :=
  ∃ x y : Nat, P x ∧ P y ∧ y<x ∧ (x:Int)-y=offset

/-- Three occupied offsets alone force translation zero in the full true row. -/
theorem certificate {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (sites : List Nat) (edges : List Edge) (distinct : edges.Nodup)
    (covered : ∀e∈edges,e.1∈sites ∧ e.2∈sites)
    (valid : ∀e∈edges,P e.1 ∧ P e.2 ∧ e.2<e.1)
    (many : 2*sites.length<edges.length) :
    ∃a b c d : Nat, (a,b)∈edges ∧ (a,c)∈edges ∧ (d,b)∈edges ∧
      ∀s : Int, Occurs P ((a:Int)-b+s) → Occurs P ((a:Int)-c+s) →
        Occurs P ((d:Int)-b+s) → s=0 := by
  obtain ⟨a,b,c,d,ab,ac,db,bc,ad⟩ := path sites edges distinct covered many
  refine ⟨a,b,c,d,ab,ac,db,?_⟩
  intro s h₁ h₂ h₃
  obtain ⟨u,v,hu,hv,uv,eq₁⟩ := h₁
  obtain ⟨w,x,hw,hx,wx,eq₂⟩ := h₂
  obtain ⟨y,z,hy,hz,yz,eq₃⟩ := h₃
  obtain ⟨ha,hb,ba⟩ := valid _ ab
  obtain ⟨_,hc,ca⟩ := valid _ ac
  obtain ⟨hd,_,bd⟩ := valid _ db
  have fixed := PositiveGapFingerprint.unique hP ha hb hc hd hu hv hw hx hy hz
    ba ca bd bc (Ne.symm ad) uv wx yz (by omega) (by omega)
  omega

end Erdos41.PositiveGapWord
#print axioms Erdos41.PositiveGapWord.path
#print axioms Erdos41.PositiveGapWord.certificate
