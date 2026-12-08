module
prelude
public import PrimeFloorLookup
public import WitegCapacityIndex
@[expose] public section
namespace WitegPrimePoolCover
open WitegFiniteAbundance

/-- A predicate available to the mathematical allocation theorem. Every
number smaller than the candidate is checked as a potential divisor. -/
def genuine (w p : Nat) : Bool :=
  early w p && (List.range p).all (fun d => decide (d ∣ p → d=1))

theorem genuine_iff {w p : Nat} :
    genuine w p = true ↔ early w p = true ∧ ∀ d, d ∣ p → d=1 ∨ d=p := by
  constructor
  · intro h
    obtain ⟨allowed,tests⟩ := Bool.and_eq_true_iff.mp h
    have threshold := (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1).1
    refine ⟨allowed,fun d hd => ?_⟩
    by_cases same : d=p
    · exact Or.inr same
    · have le := Nat.le_of_dvd (by omega : 0<p) hd
      have lt : d<p := by omega
      exact Or.inl ((of_decide_eq_true (List.all_eq_true.mp tests d (List.mem_range.mpr lt))) hd)
  · rintro ⟨allowed,pr⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨allowed,List.all_eq_true.mpr (fun d mem => decide_eq_true (fun hd => ?_))⟩
    exact (pr d hd).resolve_right (Nat.ne_of_lt (List.mem_range.mp mem))

/-- A slab enumerated under a stronger predicate contains only
numbers passing it, and every listed pair also occurs under a weaker test. -/
theorem candidate_lift {L w p d : Nat} {tags : List Nat} {f g : Nat → Bool}
    (imp : ∀ n, f n = true → g n = true) (h : (p,d) ∈ slabCandidates L w tags f) :
    f p = true ∧ (p,d) ∈ slabCandidates L w tags g := by
  obtain ⟨odd,memOdd,inner⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,hpair⟩ := List.mem_filterMap.mp inner
  dsimp only at hpair
  split at hpair
  · rename_i bounds
    have val := Option.some.inj hpair
    have hp := congrArg Prod.fst val
    have hd := congrArg Prod.snd val
    change 2^slabExponent L (w^i*odd)*(w^i*odd)-1 = p at hp
    change odd = d at hd
    subst p
    subst d
    refine ⟨bounds.2.2.2,List.mem_flatMap.mpr ⟨odd,memOdd,List.mem_filterMap.mpr ⟨i,hi,?_⟩⟩⟩
    dsimp only
    rw [if_pos ⟨bounds.1,bounds.2.1,bounds.2.2.1,imp _ bounds.2.2.2⟩]
  · contradiction

def bandPool (L w : Nat) (tags : List Nat) : List (Nat × Nat) :=
  (List.range 6).flatMap fun j => slabCandidates (L*2^j) w tags (genuine w)

def rawMinimum (L Z q : Nat) (tags : List Nat) (live : List (Nat × Nat)) : Nat :=
  (live.filter (fun pd =>
    1 < pd.2 && (((tags.filter (fun t => pd.2 % t == 0)).min?).getD 0) == q)).foldl
      (fun n pd => min n pd.1) (min (64*L) (2*q*min L Z-1))

theorem band_subset {w L Z : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    {pd : Nat × Nat} (hit : pd ∈ bandPool L w tags) : pd ∈ es.flatMap survivors := by
  obtain ⟨p,d⟩ := pd
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨allowed,weak⟩ := candidate_lift (g:=early w)
    (fun _ ok => (genuine_iff.mp ok).1) mem
  exact live_of_prime_at cert (List.mem_range.mp hj) weak (genuine_iff.mp allowed).2

private theorem le_foldr_min {a target : Nat} {xs : List Nat} (start : a≤target)
    (each : ∀ v ∈ xs, a≤v) : a ≤ xs.foldr Nat.min target := by
  induction xs with
  | nil => exact start
  | cons v vs ih =>
    exact Nat.le_min.mpr ⟨each v (List.Mem.head _),ih (fun x hx => each x (List.Mem.tail _ hx))⟩

theorem recorded_le_reference {w L Z q f : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (mem : (q,f) ∈ floors) (hq : 0<q) :
    f ≤ max (max L (2*q-1)) (WitegCapacityIndex.referenceFloor tags q
      (min (64*L) (2*q*min L Z-1)) (bandPool L w tags)) := by
  rw [recorded_floor_le cert mem]
  change max L (max (2*q-1) (rawMinimum L Z q tags (es.flatMap survivors))) ≤ _
  rw [← Nat.max_assoc]
  apply Nat.max_le.mpr
  refine ⟨Nat.le_max_left _ _,Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
  apply le_foldr_min
  · exact fold_min_le_initial _ _
  · intro p hp
    obtain ⟨⟨n,d⟩,part,pval⟩ := List.mem_map.mp hp
    change n=p at pval
    subst n
    obtain ⟨hit,pay⟩ := List.mem_filter.mp part
    have charge := (WitegCapacityIndex.pays_iff_least hq).mp pay
    apply fold_min_le_hit (d:=d)
    exact List.mem_filter.mpr ⟨band_subset cert hit, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true charge.1, beq_iff_eq.mpr charge.2.symm⟩⟩
#print axioms recorded_le_reference
end WitegPrimePoolCover
