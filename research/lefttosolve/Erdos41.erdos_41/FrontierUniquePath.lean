module
prelude
public import FrontierCachedSearch
public import FrontierNormalization
public import Init.Data.List.OfFn

@[expose] public section
namespace Erdos41.FrontierUniquePath

/-- Prove that every admissible next value either agrees with the target
or has no feasible continuation of the indicated length. -/
def alternatives (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (r : List Nat) (wanted : Nat) : Bool :=
  let cap := d (depth+1)
  FrontierSearch.allBits (fun x => (FrontierExactBitset.twiceMask r).testBit (2*x) ||
    decide (x=wanted) || FrontierCachedSearch.run ceiling d k (depth+1) (x::r))
    (cap.log2+1) 0 (FrontierSearch.available FrontierBitset.blocked cap r)

/-- Check one divergent branch at its first coordinate of disagreement. -/
theorem next_eq {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (ceiling : Nat)
    (d : Nat → Nat) (depth : Nat) (r tail : List Nat) (x wanted : Nat)
    (rowCap : ∀a∈r,a≤ceiling) (xCap : x≤ceiling)
    (rowP : PrefixTransplant.Supported P r) (tailP : PrefixTransplant.Supported P (x::tail))
    (fits : RootedFrontier.Follows d depth r (x::tail))
    (checked : alternatives ceiling d tail.length depth r wanted=true) : x=wanted := by
  obtain ⟨above,cap,next⟩ := fits
  have px := tailP x (by simp)
  have fresh : x∉r := fun h => Nat.lt_irrefl _ (above x h)
  have single : (FrontierBitset.blocked r).testBit x=false := by
    cases h : (FrontierBitset.blocked r).testBit x with
    | false => rfl
    | true => exact False.elim (FrontierBitset.blocked_excludes hp r rowP x fresh h px)
  have double : (FrontierExactBitset.twiceMask r).testBit (2*x)=false := by
    cases h : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | false => rfl
    | true => exact False.elim (FrontierExactBitset.twice_excludes hp r rowP x fresh h px)
  have bit := FrontierSearch.available_hit _ _ _ _ cap above single
  have val := FrontierSearch.at_bit _ _ 0 _ x (Nat.lt_of_le_of_lt cap Nat.lt_log2_self) bit
    (show FrontierSearch.allBits _ _ _ _=true from checked)
  by_cases yes : x=wanted
  · exact yes
  · have rest : FrontierCachedSearch.run ceiling d tail.length (depth+1) (x::r)=true := by
      simpa [Nat.zero_add,double,yes] using val
    have newBound (a : Nat) (ha : a∈x::r) : a≤ceiling := by
      rcases List.mem_cons.mp ha with rfl|ha
      · exact xCap
      · exact rowCap a ha
    rw [FrontierCachedSearch.run_eq _ _ _ _ _ newBound] at rest
    apply False.elim
    apply FrontierCandidates.refutes hp d tail.length (depth+1) (x::r) tail rest _ _ rfl next
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact px
      · exact rowP a ha
    · intro a ha
      exact tailP a (by simp [ha])

/-- Certify off-path subtrees independently from a finite candidate cover,
while preserving the target child. -/
theorem of_children (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (r kids : List Nat)
    (wanted : Nat)
    (cover : FrontierSearch.allBits (fun x => (FrontierExactBitset.twiceMask r).testBit (2*x) ||
      decide (x=wanted) || kids.contains x) ((d (depth+1)).log2+1) 0
      (FrontierSearch.available FrontierBitset.blocked (d (depth+1)) r)=true)
    (dead : kids.all (fun x => FrontierCachedSearch.run ceiling d k (depth+1) (x::r))=true) :
    alternatives ceiling d k depth r wanted=true := by
  apply FrontierSplitting.mono
    (fun x => (FrontierExactBitset.twiceMask r).testBit (2*x) || decide (x=wanted) || kids.contains x)
    _ _ _ _ _ cover
  intro x hx
  cases old : (FrontierExactBitset.twiceMask r).testBit (2*x) with
  | true => simp
  | false =>
    by_cases same : x=wanted
    · simp [same]
    · have mem : x∈kids := by simpa [old,same] using hx
      simpa [old,same] using List.all_eq_true.mp dead x mem

def Check (ceiling : Nat) (d : Nat → Nat) : Nat → List Nat → List Nat → Prop
  | _, _, [] => True
  | depth, r, x::xs => alternatives ceiling d xs.length depth r x=true ∧ Check ceiling d (depth+1) (x::r) xs

/-- The certificate proves uniqueness among all actual B₃ continuations.
Existence of the listed row can be checked independently. -/
theorem only {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (ceiling : Nat) (d : Nat → Nat)
    (depth : Nat) (r candidate target : List Nat) (rowCap : ∀a∈r,a≤ceiling)
    (tailCap : ∀a∈candidate,a≤ceiling) (rp : PrefixTransplant.Supported P r)
    (cp : PrefixTransplant.Supported P candidate) (len : candidate.length=target.length)
    (fits : RootedFrontier.Follows d depth r candidate) (checked : Check ceiling d depth r target) :
    candidate=target := by
  induction target generalizing depth r candidate with
  | nil => exact List.length_eq_zero_iff.mp len
  | cons x xs ih =>
    cases candidate with
    | nil => simp at len
    | cons y ys =>
      have lt : ys.length=xs.length := by simpa using len
      have eq := next_eq hp ceiling d depth r ys y x rowCap (tailCap y (by simp)) rp cp fits
        (lt.symm ▸ checked.1)
      subst y
      have bound (a : Nat) (ha : a∈x::r) : a≤ceiling := by
        rcases List.mem_cons.mp ha with rfl|ha
        · exact tailCap a (by simp)
        · exact rowCap a ha
      have supported (a : Nat) (ha : a∈x::r) : P a := by
        rcases List.mem_cons.mp ha with rfl|ha
        · exact cp a (by simp)
        · exact rp a ha
      exact congrArg (List.cons x) (ih (depth+1) (x::r) ys bound
        (fun a ha => tailCap a (by simp [ha])) supported (fun a ha => cp a (by simp [ha]))
        lt fits.2.2 checked.2)

/-- Convert a zero-rooted uniqueness certificate into literal equality of
the forward list of coordinates of an arbitrary indexed B₃ row. -/
theorem indexed (ceiling : Nat) (d : Nat → Nat) (k : Nat) (target : List Nat)
    (len : target.length=k) (checked : Check ceiling d 1 [0] target)
    (rangeBound : ∀i : Fin (k+1), d (i.val+1)≤ceiling)
    (f : Fin (k+1) → Nat) (first : f 0=0) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i, f i≤d (i.val+1)) : List.ofFn f=0::target := by
  let tail := List.ofFn (fun i : Fin k => f i.succ)
  have shape : List.ofFn f=0::tail := by rw [List.ofFn_succ,first]
  have inc : (List.ofFn f).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [List.getElem_ofFn] using strict ⟨i,by simpa only [List.length_ofFn] using hi⟩
      ⟨j,by simpa only [List.length_ofFn] using hj⟩ hij
  have supported (a : Nat) (ha : a∈tail) : ∃i,f i=a := by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp ha
    exact ⟨i.succ,eq⟩
  have bounded (a : Nat) (ha : a∈tail) : a≤ceiling := by
    obtain ⟨i,rfl⟩ := supported a ha
    exact Nat.le_trans (bounds i) (rangeBound i)
  have follows : RootedFrontier.Follows d 1 [0] tail := by
    apply RootedCubicBridge.follows_of_bounds
    · simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] using shape ▸ inc
    · intro i hi
      have ik : i<k := by simpa [tail] using hi
      have b := bounds (Fin.succ (⟨i,ik⟩ : Fin k))
      simpa [tail,hi,ik,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
  have rSupp : PrefixTransplant.Supported (fun a => ∃i,f i=a) [0] := by
    intro a ha
    exact ⟨0,first.trans (List.mem_singleton.mp ha).symm⟩
  have eq := only hb ceiling d 1 [0] tail target (by simp) bounded rSupp supported
    (by simp [tail,len]) follows checked
  exact shape.trans (congrArg (List.cons 0) eq)

end Erdos41.FrontierUniquePath
#print axioms Erdos41.FrontierUniquePath.next_eq
#print axioms Erdos41.FrontierUniquePath.only
#print axioms Erdos41.FrontierUniquePath.indexed
