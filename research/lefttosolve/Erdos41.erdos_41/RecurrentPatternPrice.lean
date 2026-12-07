module
prelude
public import PairTranslateLimits
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Div.Lemmas
public import Init.Grind
public import Init.GrindInstances.Ring.Nat

@[expose] public section
namespace Erdos41.RecurrentPatternPrice
open ListTripleBridge CrossPairProgressions RecurrentPairPatterns PairTranslateLimits

def PairCollision (S : Nat → Prop) : Prop :=
  ∃a b c d,S a ∧ S b ∧ S c ∧ S d ∧ a+b=c+d ∧ a≠c ∧ a≠d

private theorem supported {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀w∈[a,b,c],P w := by
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

private theorem pair_unique {P : Nat → Prop} (B : Unique P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (eq : a+b=c+d) :
    a=c ∨ a=d := by
  have perm := B [a,b,c] [c,d,c] (supported ha hb hc) (supported hc hd hc)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := perm.mem_iff.mp (show a∈[a,b,c] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h <;> omega

/-- A repeated non-Sidon pattern of genuine pair sums adds injectively
to the entire site predicate. -/
theorem direct {P S : Nat → Prop} (B : Unique P) {t t' : Nat}
    (different : t≠t') (first : Occurs P S t) (second : Occurs P S t')
    (collision : PairCollision S) : Direct P S := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq,ac,ad⟩ := collision
  intro x y u v hx hy hu hv totals
  rcases Classical.em (x=y) with done|xy
  · exact done
  · have pic := (RecurrentPairPatterns.classify B hu hv hy hx (Ne.symm xy)
      (by omega) different first second).1
    obtain ⟨A,hA,Ae⟩ := pic _ ha
    obtain ⟨B',hB,Be⟩ := pic _ hb
    obtain ⟨C,hC,Ce⟩ := pic _ hc
    obtain ⟨D,hD,De⟩ := pic _ hd
    have choice := pair_unique B hA hB hC hD (by omega)
    rcases choice with h|h <;> omega

private theorem count_codes (n m : Nat) (code : Nat → Nat)
    (bounded : ∀i,i<n → code i<m)
    (inj : ∀i j,i<n → j<n → code i=code j → i=j) : n≤m := by
  let codes := (List.range n).map code
  have nd : codes.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (List.range n).Nodup from List.nodup_range)
    intro i j hi hj ne eq
    exact ne (inj i j (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
  have sub : codes ⊆ List.range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bounded i (List.mem_range.mp hi))
  simpa only [codes,List.length_range,List.length_map] using nd.length_le_of_subset sub

private theorem rectangle (n m L : Nat) (F : Nat → Nat → Nat)
    (bound : ∀i j,i<n → j<m → F i j<L)
    (inj : ∀i j k l,i<n → j<m → k<n → l<m → F i j=F k l → i=k ∧ j=l) : n*m≤L := by
  rcases Nat.eq_zero_or_pos m with mz|mp
  · simp [mz]
  · let code := fun k => F (k/m) (k%m)
    have row (k : Nat) (hk : k<n*m) : k/m<n := (Nat.div_lt_iff_lt_mul mp).mpr hk
    apply count_codes (n*m) L code
    · intro k hk
      exact bound _ _ (row k hk) (Nat.mod_lt _ mp)
    · intro k l hk hl eq
      obtain ⟨ra,rb⟩ := inj _ _ _ _ (row k hk) (Nat.mod_lt _ mp) (row l hl) (Nat.mod_lt _ mp) eq
      have kd := Nat.mod_add_div k m
      have ld := Nat.mod_add_div l m
      rw [ra,rb] at kd
      omega

/-- Large patterns automatically violate Sidon on two disjoint halves.
The cardinal test uses only the supplied offsets. -/
theorem collision_of_width {S : Nat → Prop} (k W : Nat) (s : Nat → Nat)
    (sites : ∀i,i<2*k → S (s i) ∧ s i≤W)
    (distinct : ∀i j,i<2*k → j<2*k → s i=s j → i=j)
    (full : 2*W+1<k*k) : PairCollision S := by
  rcases Classical.em (PairCollision S) with good|none
  · exact good
  · have cap : k*k≤2*W+1 := by
      apply rectangle k k (2*W+1) (fun i j => s i+s (k+j))
      · intro i j hi hj
        have l := (sites i (by omega)).2
        have r := (sites (k+j) (by omega)).2
        omega
      · intro i j h l hi hj hh hl eq
        have A := sites i (by omega)
        have B := sites (k+j) (by omega)
        have C := sites h (by omega)
        have D := sites (k+l) (by omega)
        have between : s i≠s (k+l) := by
          intro same
          have impossible := distinct i (k+l) (by omega) (by omega) same
          omega
        rcases Classical.em (s i=s h) with yes|no
        · have th := distinct i h (by omega) (by omega) yes
          have later : s (k+j)=s (k+l) := by omega
          have tj := distinct (k+j) (k+l) (by omega) (by omega) later
          exact ⟨th,by omega⟩
        · exact False.elim (none ⟨s i,s (k+j),s h,s (k+l),A.1,B.1,C.1,D.1,eq,no,between⟩)
    omega

/-- A unit-capacity rectangular incidence bound on every translated
site window against a repeated, non-Sidon pair-label pattern. -/
theorem windows {P S : Nat → Prop} (D : Direct P S)
    (n m H W : Nat) (a s : Nat → Nat)
    (sites : ∀i,i<n → P (a i) ∧ a i≤H) (labels : ∀j,j<m → S (s j) ∧ s j≤W)
    (ia : ∀i j,i<n → j<n → a i=a j → i=j)
    (is : ∀i j,i<m → j<m → s i=s j → i=j) : n*m≤H+W+1 := by
  apply rectangle n m (H+W+1) (fun i j => a i+s j)
  · intro i j hi hj
    have sa := (sites i hi).2
    have sb := (labels j hj).2
    omega
  · intro i j k l hi hj hk hl eq
    have same := D (a i) (a k) (s j) (s l) (sites i hi).1 (sites k hk).1
      (labels j hj).1 (labels l hl).1 eq
    exact ⟨ia i k hi hk same,is j l hj hl (by omega)⟩

end Erdos41.RecurrentPatternPrice
#print axioms Erdos41.RecurrentPatternPrice.direct
#print axioms Erdos41.RecurrentPatternPrice.collision_of_width
#print axioms Erdos41.RecurrentPatternPrice.windows
