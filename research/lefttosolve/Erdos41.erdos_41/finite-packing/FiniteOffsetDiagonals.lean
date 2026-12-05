module

prelude
public import CubicGeometricCertificate

@[expose] public section
namespace Erdos41.FiniteOffsetDiagonals
open IntegerHistogram PrimitiveQuarticMass WindowEnergyExpansion QuadrupleEnumeration
open WindowOverlapCapacity FiniteRankWeightTest CubicRankBins

/-- A rank-bin offset, an orientation, and a position along its diagonal. -/
abbrev Index := Nat × (Nat × Nat)

def orientations (d : Nat) : Nat := if d=0 then 1 else 2

def slice (J : Nat) (s : Nat → Nat) (d : Nat) : List Index :=
  (pairs (List.range (J-d-s d)) (List.range (orientations d))).map (fun rz => (d,rz))

def indices (J M : Nat) (s : Nat → Nat) : List Index :=
  (List.range (M+1)).flatMap (slice J s)

def atPair (s : Nat → Nat) (v : Index) : Nat × Nat :=
  let j := s v.1+v.2.2
  if v.2.1=0 then (j,j+v.1) else (j+v.1,j)

theorem in_slice (J : Nat) (s : Nat → Nat) (d : Nat) (v : Index) :
    v∈slice J s d ↔ v.1=d ∧ v.2.1<orientations d ∧ v.2.2<J-d-s d := by
  obtain ⟨u,r,z⟩ := v
  constructor
  · intro mem
    obtain ⟨⟨r',z'⟩,h,e⟩ := List.mem_map.mp mem
    cases e
    have hh := (mem_pairs _ _ _).mp h
    exact ⟨rfl,List.mem_range.mp hh.1,List.mem_range.mp hh.2⟩
  · rintro ⟨rfl,hr,hz⟩
    exact List.mem_map.mpr ⟨(r,z),(mem_pairs _ _ _).mpr
      ⟨List.mem_range.mpr hr,List.mem_range.mpr hz⟩,rfl⟩

theorem in_indices (J M : Nat) (s : Nat → Nat) (v : Index) :
    v∈indices J M s ↔ v.1≤M ∧ v.2.1<orientations v.1 ∧ v.2.2<J-v.1-s v.1 := by
  constructor
  · intro h
    obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨eq,hr,hz⟩ := (in_slice J s d v).mp mem
    subst d
    exact ⟨by have := List.mem_range.mp hd; omega,hr,hz⟩
  · rintro ⟨hd,hr,hz⟩
    exact List.mem_flatMap.mpr ⟨v.1,List.mem_range.mpr (by omega),
      (in_slice J s _ _).mpr ⟨rfl,hr,hz⟩⟩

theorem distinct (J M : Nat) (s : Nat → Nat) : (indices J M s).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro d _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (pairs_distinct _ _ List.nodup_range List.nodup_range)
    intro a b _ _ different eq
    exact different (congrArg Prod.snd eq)
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro d e hd he different v hv u hu eq
    subst u
    exact different (((in_slice J s d v).mp hv).1.symm.trans ((in_slice J s e v).mp hu).1)

private def recover (s : Nat → Nat) (p : Nat × Nat) : Index :=
  let d := (p.1-p.2)+(p.2-p.1)
  (d,if p.1≤p.2 then 0 else 1,min p.1 p.2-s d)

private theorem left_inverse (J M : Nat) (s : Nat → Nat) (v : Index) (hv : v∈indices J M s) :
    recover s (atPair s v)=v := by
  obtain ⟨d,r,z⟩ := v
  obtain ⟨_,hr,_⟩ := (in_indices J M s (d,r,z)).mp hv
  change r<orientations d at hr
  by_cases zero : r=0
  · subst r
    simp [recover,atPair,Nat.min_def]
  · have dd : d≠0 := by
      intro eq
      simp [orientations,eq] at hr
      omega
    have rone : r=1 := by simp [orientations,dd] at hr; omega
    subst r
    have no : ¬s d+z+d≤s d+z := by omega
    simp [recover,atPair,no,Nat.min_def]

theorem admissible (J M : Nat) (s : Nat → Nat) (v : Index) (hv : v∈indices J M s) :
    atPair s v∈pairs (List.range J) (List.range J) := by
  obtain ⟨d,r,z⟩ := v
  obtain ⟨_,_,hz⟩ := (in_indices J M s (d,r,z)).mp hv
  change z<J-d-s d at hz
  apply (mem_pairs _ _ _).mpr
  by_cases forward : r=0 <;>
    simp only [atPair,forward,if_true,if_false,List.mem_range] <;> constructor <;> omega

private theorem single {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α) (f : α → Int) :
    total (fun x => if x=p then f x else 0) xs = if p∈xs then f p else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [total,ih tail]
    by_cases eq : x=p
    · subst x
      simp [fresh]
    · have ne : p≠x := Ne.symm eq
      simp [eq,ne]

/-- Sum over a list of distinct selected entries inside a distinct ambient
list; only nonnegativity of the ambient weights is required. -/
theorem subset_sum {α : Type} [DecidableEq α] (small big : List α) (f : α → Int)
    (nd : small.Nodup) (bd : big.Nodup) (sub : small ⊆ big) (pos : ∀x∈big,0≤f x) :
    total f small≤total f big := by
  let delta (x y : α) := if y=x then f y else 0
  have split : total f small=total (fun x => total (delta x) big) small := by
    apply total_congr
    intro x hx
    rw [show total (delta x) big=(if x∈big then f x else 0) from single big bd x f]
    simp [sub hx]
  rw [split,total_flip]
  apply total_mono
  intro y hy
  have eq : (fun x => delta x y)=(fun x => if x=y then f x else 0) := by
    funext x
    by_cases h : x=y
    · simp [delta,h]
    · simp [delta,h,Ne.symm h]
  rw [eq,single small nd]
  by_cases member : y∈small <;> simp [member,pos y hy]

/-- Exact diagonal lower bound. Each offset contributes J-d-s(d) locations
and two orientations except at offset zero, where the diagonal is counted
once. No disjointness or multiplicity assumptions are left to the caller. -/
theorem lower (J M : Nat) (s : Nat → Nat) (f : Nat × Nat → Int) (c : Nat → Int)
    (pos : ∀p∈pairs (List.range J) (List.range J),0≤f p)
    (point : ∀v∈indices J M s,c v.1≤f (atPair s v)) :
    total (fun d => ((orientations d*(J-d-s d):Nat):Int)*c d) (List.range (M+1)) ≤
    total f (pairs (List.range J) (List.range J)) := by
  let selected := (indices J M s).map (atPair s)
  have nd : selected.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (distinct J M s)
    intro v u hv hu different eq
    have back := congrArg (recover s) eq
    rw [left_inverse J M s v hv,left_inverse J M s u hu] at back
    exact different back
  have sub : selected ⊆ pairs (List.range J) (List.range J) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact admissible J M s v hv
  have sum := subset_sum selected _ f nd (pairs_distinct _ _ List.nodup_range List.nodup_range) sub pos
  change total f ((indices J M s).map (atPair s))≤_ at sum
  rw [total_map] at sum
  have component := total_mono (indices J M s) (fun v => c v.1) (fun v => f (atPair s v)) point
  have h := Int.le_trans component sum
  change total (fun v : Index => c v.1) ((List.range (M+1)).flatMap (slice J s))≤_ at h
  rw [flatten] at h
  have count (d : Nat) : total (fun v : Index => c v.1) (slice J s d)=
      ((orientations d*(J-d-s d):Nat):Int)*c d := by
    unfold slice
    rw [total_map]
    change total (fun _ => c d) _=_
    rw [const_total,pairs_length,List.length_range,List.length_range]
  simpa only [count] using h

end Erdos41.FiniteOffsetDiagonals
#print axioms Erdos41.FiniteOffsetDiagonals.distinct
#print axioms Erdos41.FiniteOffsetDiagonals.subset_sum
#print axioms Erdos41.FiniteOffsetDiagonals.lower
