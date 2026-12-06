module

prelude
public import FiniteTestHistogram
public import Init.Data.List.Impl

@[expose] public section
namespace Erdos41.RankIntervals
open IntegerHistogram FiniteRankWeightTest FiniteTestHistogram

def members (K : Nat → Nat) (j : Nat) : List Nat :=
  (List.range (K j-K (j+1))).map fun z => K (j+1)+z+1

theorem length (K : Nat → Nat) (j : Nat) :
    (members K j).length=K j-K (j+1) := by simp [members]

theorem mem (K : Nat → Nat) (j i : Nat) :
    i∈members K j ↔ K (j+1)<i ∧ i≤K j := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have sz := List.mem_range.mp hz
    constructor <;> omega
  · rintro ⟨lo,hi⟩
    apply List.mem_map.mpr
    exact ⟨i-K (j+1)-1,List.mem_range.mpr (by omega),by omega⟩

theorem distinct (K : Nat → Nat) (j : Nat) : (members K j).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro a b _ _ ne equal
  apply ne
  change K (j+1)+a+1=K (j+1)+b+1 at equal
  omega

theorem disjoint (K : Nat → Nat) (J : Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a)
    (j k : Nat) (hj : j<J) (hk : k<J) (i : Nat)
    (h₁ : i∈members K j) (h₂ : i∈members K k) : j=k := by
  obtain ⟨jl,jh⟩ := (mem K j i).mp h₁
  obtain ⟨kl,kh⟩ := (mem K k i).mp h₂
  by_cases lt : j<k
  · have h := decreasing (j+1) k (by omega) (by omega)
    omega
  by_cases gt : k<j
  · have h := decreasing (k+1) j (by omega) (by omega)
    omega
  omega

def ranks (K : Nat → Nat) (J : Nat) : List Nat := (List.range J).flatMap (members K)

theorem rank_distinct (K : Nat → Nat) (J : Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a) :
    (ranks K J).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun j _ => distinct K j
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j k hj hk different i hi u hu equal
    subst u
    exact different (disjoint K J decreasing j k (List.mem_range.mp hj) (List.mem_range.mp hk) i hi hu)

noncomputable def label (K : Nat → Nat) (J i : Nat) : Nat := by
  classical
  exact if h : ∃j,j<J ∧ i∈members K j then Classical.choose h else 0

theorem label_correct (K : Nat → Nat) (J : Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a)
    (j : Nat) (hj : j∈List.range J) (i : Nat) (hi : i∈members K j) :
    label K J i=j := by
  classical
  have h : ∃k,k<J ∧ i∈members K k := ⟨j,List.mem_range.mp hj,hi⟩
  rw [label,dif_pos h]
  exact disjoint K J decreasing _ j (Classical.choose_spec h).1 (List.mem_range.mp hj) i
    (Classical.choose_spec h).2 hi

theorem size_le (K : Nat → Nat) (J : Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a) :
    (ranks K J).length≤K 0 := by
  let rs := ranks K J
  have limits {i : Nat} (hi : i∈rs) : 0<i ∧ i≤K 0 := by
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨lo,up⟩ := (mem K j i).mp h
    have rank := List.mem_range.mp hj
    have cap := decreasing 0 j (Nat.zero_le _) (by omega)
    omega
  have nd : (rs.map (fun i => i-1)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (rank_distinct K J decreasing)
    intro i j hi hj neq equal
    obtain ⟨pi,_⟩ := limits hi
    obtain ⟨pj,_⟩ := limits hj
    apply neq
    omega
  have sub : rs.map (fun i => i-1) ⊆ List.range (K 0) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    obtain ⟨lo,up⟩ := limits hi
    apply List.mem_range.mpr
    omega
  simpa only [List.length_map,List.length_range] using nd.length_le_of_subset sub

def cell (T G : Nat → Nat) (H J j : Nat) : Cell :=
  ⟨if j=J then -(H:Int) else (T (j+1):Int),(T j:Int),G j⟩

def cells (T G : Nat → Nat) (H J : Nat) : List Cell :=
  (List.range (J+1)).map (cell T G H J)

/-- The entire initial interval through T_j lies under cells with heights
at least G_j when the heights are nondecreasing. -/
theorem test_lower (T G : Nat → Nat) (H J j : Nat) (hj : j≤J)
    (increasing : ∀a b : Nat,a≤b → b≤J → G a≤G b) (t : Int)
    (lo : -(H:Int)<t) (hi : t≤T j) :
    G j≤level (cells T G H J) t := by
  have find (depth : Nat) : ∀k,J-k=depth → k≤J → t≤T k →
      ∃u,k≤u ∧ u≤J ∧ (cell T G H J u).lo<t ∧ t≤(cell T G H J u).hi := by
    induction depth with
    | zero =>
      intro k dist hk bound
      have last : k=J := by omega
      exact ⟨k,Nat.le_refl _,hk,by simpa [cell,last] using lo,bound⟩
    | succ depth ih =>
      intro k dist hk bound
      have last : k≠J := by omega
      by_cases fresh : (T (k+1):Int)<t
      · exact ⟨k,Nat.le_refl _,hk,by simpa [cell,last] using fresh,bound⟩
      obtain ⟨u,ku,uj,cl,ch⟩ := ih (k+1) (by omega) (by omega) (by omega)
      exact ⟨u,by omega,uj,cl,ch⟩
  obtain ⟨u,ju,uj,cl,ch⟩ := find (J-j) j rfl hj hi
  have inList : cell T G H J u∈cells T G H J :=
    List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩
  exact Nat.le_trans (increasing j u ju uj) (at_cell _ t _ inList ⟨cl,ch⟩)

end Erdos41.RankIntervals
#print axioms Erdos41.RankIntervals.rank_distinct
#print axioms Erdos41.RankIntervals.label_correct
#print axioms Erdos41.RankIntervals.size_le
#print axioms Erdos41.RankIntervals.test_lower
