import EightMarkings
import SevenCost
import SevenUnique
import SevenInput

namespace Erdos19.EightExtend

open E19Seven

def sixBases : List (List Nat) :=
  cores.flatMap fun core =>
    (privateChoices (degrees core)).filterMap fun counts =>
      let occupied := baseSites core counts
      if occupied.length≤13 ∧ spentCost core counts+4≤23 then
        some (occupied++List.replicate (13-occupied.length) 0)
      else none

private theorem zero_part (xs : List Nat) :
    (xs.filter fun x => !(x != 0))=List.replicate (xs.count 0) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x=0
    · subst x
      simp [List.count_cons,ih,List.replicate_succ]
    · simp [List.count_cons,zero,ih]

private theorem padded_base (points : List Nat) (old : Nat → Nat) (base : List Nat)
    (size : points.length=13) (nonzero : base.Perm (occupiedBase points old)) :
    (points.map old).Perm (base++List.replicate (13-base.length) 0) := by
  let all:=points.map old
  have split := partition_filter all (fun x => x!=0)
  rw [zero_part] at split
  change all.Perm (occupiedBase points old++List.replicate (all.count 0) 0) at split
  have count := split.length_eq
  have b := nonzero.length_eq
  have a : all.length=13 := by simpa [all] using size
  simp only [List.length_append,List.length_replicate] at count
  have zeros : all.count 0=13-base.length := by omega
  rw [zeros] at split
  exact split.trans (nonzero.symm.append (List.Perm.refl _))

/-- Recover the exact six-clique seed, including its physical incidence multiset and cost. -/
theorem registered_six_seed (points : List Nat) (inc : Nat → Nat → Bool)
    (seventh eighth : Nat → Bool) (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<6 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (early : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (s7 : 3≤points.countP seventh ∧ points.countP seventh≤5)
    (s8 : 3≤points.countP eighth ∧ points.countP eighth≤5)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP seventh)+
      cost (points.countP eighth)≤23) :
    ∃ core counts,core∈cores ∧ counts∈privateChoices (degrees core) ∧
      (baseSites core counts).length≤13 ∧ spentCost core counts+4≤23 ∧
      (baseSites core counts).Perm (occupiedBase points (signature inc)) ∧
      spentCost core counts=((earlierSizes points inc).map cost).sum := by
  let old:=signature inc
  let occupied:=occupiedBase points old
  let low:=occupied.filter (fun x => !(decide (x∈highSites)))
  let counts:=multiplicities low
  obtain ⟨core,found,types⟩ := geometric_six_clique points inc (Nat.le_of_eq thirteen) meet linear
  have separate : ∀ x∈points,∀ y∈points,∀ q,q∈pairCells (old x) → q∈pairCells (old y) → x=y := by
    intro x hx y hy q xhit yhit
    have range := List.mem_range.mp (geometric_pair_range (signature_range inc x) xhit)
    have pairBound : ∀ j : Fin 15,(linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧
        (linePairs[j.val]!).2<6 := by decide +kernel
    obtain ⟨lt,hi⟩ := pairBound ⟨q,range⟩
    obtain ⟨xi,xj⟩ := (signature_pair inc x q range).mp xhit
    obtain ⟨yi,yj⟩ := (signature_pair inc y q range).mp yhit
    exact linear _ _ lt hi x hx y hy xi xj yi yj
  have high : core.Perm (occupied.filter (fun x => decide (x∈highSites))) := by
    rw [occupied_high,←intersection_multiset points old distinct separate]
    exact types
  have bounded : ∀ x∈occupied,x≠0 ∧ x<64 := by
    intro x hx
    obtain ⟨mem,nz⟩ := List.mem_filter.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨by simpa using nz,signature_range inc v⟩
  have reduced : (baseSites core counts).Perm occupied := base_recovers occupied core bounded high
  have priv := private_choices_complete (fits_from_geometry core low points inc reduced early)
  have costEq := measured_costs core low points inc reduced
  have sc := last_cost_min _ s7.1 s7.2
  have ec := last_cost_min _ s8.1 s8.2
  have reserve : spentCost core counts+4≤23 := by
    change spentCost core (multiplicities low)+4≤23
    omega
  have countLe : (baseSites core counts).length≤13 := by
    rw [reduced.length_eq]
    have h:= List.length_filter_le (fun x : Nat => x!=0) (points.map old)
    simpa [occupied,occupiedBase,thirteen] using h
  exact ⟨core,counts,found,priv,countLe,reserve,reduced,costEq⟩

/-- Any eight-line registered geometry after choosing a six-clique enters
the two-step marking search over the exact list of viable six-line bases. -/
theorem registered_eight_extensions (points : List Nat) (inc : Nat → Nat → Bool)
    (seventh eighth : Nat → Bool) (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<6 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (early : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (s7 : 3≤points.countP seventh ∧ points.countP seventh≤5)
    (s8 : 3≤points.countP eighth ∧ points.countP eighth≤5)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP seventh)+
      cost (points.countP eighth)≤23) :
    ∃ base∈sixBases, ∃ mid∈markings 64 base, ∃ last∈markings 128 mid,
      (points.map fun p => promote (promote (signature inc p) 64 (seventh p)) 128 (eighth p)).Perm last := by
  let old:=signature inc
  obtain ⟨core,counts,found,priv,countLe,reserve,reduced,_⟩:=
    registered_six_seed points inc seventh eighth distinct thirteen meet linear early s7 s8 budget
  let base:=(baseSites core counts)++List.replicate (13-(baseSites core counts).length) 0
  have enumerate : base∈sixBases := by
    apply List.mem_flatMap.mpr
    refine ⟨core,found,List.mem_filterMap.mpr ⟨counts,priv,?_⟩⟩
    simp [countLe,reserve,base]
  obtain ⟨mid,hm,last,hl,aligned⟩:=two_line_extension_coverage points old seventh eighth base
    (padded_base points old _ thirteen reduced)
  exact ⟨base,enumerate,mid,hm,last,hl,aligned⟩

#print axioms registered_eight_extensions
end Erdos19.EightExtend
