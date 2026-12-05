module
prelude
public import FrontierAnchoredGrid
public import FrontierSearch
public import Init.Data.List.OfFn

@[expose] public section
namespace Erdos41.FrontierAnchoredPath

def capAt (d : Nat → Nat) (anchor rank i : Nat) : Nat :=
  if i<rank then min (d i) (anchor-1) else d i

/-- Upper deadlines, strict increase, and a prescribed equality coordinate. -/
def Fits (d : Nat → Nat) (cap anchor rank : Nat) : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | depth, last, x::xs => last<x ∧ x≤cap ∧ x≤capAt d anchor rank (depth+1) ∧
      (if depth+1=rank then x=anchor else x≠anchor) ∧ Fits d cap anchor rank (depth+1) x xs

/-- The anchor is already in the grid. At its assigned rank it is emitted
without a second insertion. All other ranks check the three collision masks.
A leaf succeeds precisely if the whole path agrees with the target. -/
def run (d : Nat → Nat) (cap anchor rank : Nat) :
    List Nat → Nat → Nat → Bool → FrontierCachedGrid.Grid → Bool
  | [], _, _, diverged, _ => !diverged
  | wanted::rest, depth, last, diverged, s =>
    if depth+1=rank then
      run d cap anchor rank rest (depth+1) anchor (diverged || decide (anchor≠wanted)) s
    else
      let limit := capAt d anchor rank (depth+1)
      let one := s.a32 >>> (2*cap)
      FrontierSearch.allBits (fun x => (s.a31 >>> cap).testBit (2*x) || s.a30.testBit (3*x) ||
        decide (x=anchor) || decide (cap<x) ||
        run d cap anchor rank rest (depth+1) x (diverged || decide (x≠wanted))
          (FrontierCachedGrid.step s x (cap-x)))
        (limit.log2+1) 0 (FrontierSearch.available (fun _ => one) limit [last])

private theorem subset {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (r : List Nat) (rp : PrefixTransplant.Supported P r) :
    PrefixTransplant.B3 (fun a => a∈r) := by
  intro u v hu hv
  exact hp u v (fun a ha => rp a (hu a ha)) (fun a ha => rp a (hv a ha))

/-- A successful cached tree proves equality for every supported B₃ path
obeying the prescribed anchor, with all intermediate grid invariants explicit. -/
theorem only {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (d : Nat → Nat) (cap anchor rank : Nat) (target xs row : List Nat)
    (depth last : Nat) (diverged : Bool) (s : FrontierCachedGrid.Grid)
    (valid : FrontierCachedGrid.Matches s cap row) (bound : ∀a∈row,a≤cap)
    (rp : PrefixTransplant.Supported P row) (xp : PrefixTransplant.Supported P xs)
    (old : ∀a∈row,a≤last ∨ a=anchor) (preloaded : anchor∈row)
    (lengths : xs.length=target.length) (fits : Fits d cap anchor rank depth last xs)
    (checked : run d cap anchor rank target depth last diverged s=true) :
    diverged=false ∧ xs=target := by
  induction target generalizing xs row depth last diverged s with
  | nil =>
    have e : xs=[] := List.length_eq_zero_iff.mp lengths
    exact ⟨by simpa [run] using checked,e⟩
  | cons wanted rest ih =>
    cases xs with
    | nil => simp at lengths
    | cons x xs =>
      obtain ⟨gt,xc,xlimit,position,tail⟩ := fits
      have tails : xs.length=rest.length := by simpa using lengths
      have supported (a : Nat) (ha : a∈xs) : P a := xp a (List.mem_cons_of_mem x ha)
      have oldNext (a : Nat) (ha : a∈row) : a≤x ∨ a=anchor := by
        rcases old a ha with le|eq
        · exact Or.inl (Nat.le_trans le (Nat.le_of_lt gt))
        · exact Or.inr eq
      have finish (h : (diverged || decide (x≠wanted))=false ∧ xs=rest) :
          diverged=false ∧ x::xs=wanted::rest := by
        have b := Bool.or_eq_false_iff.mp h.1
        have eq : x=wanted := by simpa using b.2
        exact ⟨b.1,by rw [eq,h.2]⟩
      by_cases atRank : depth+1=rank
      · have required : x=anchor := by simpa [atRank] using position
        subst x
        apply finish
        apply ih xs row (depth+1) anchor _ s valid bound rp supported oldNext preloaded tails tail
        simpa [run,atRank] using checked
      · have other : x≠anchor := by simpa [atRank] using position
        have fresh : x∉row := by
          intro mem
          rcases old x mem with le|eq
          · omega
          · exact other eq
        have nextP (a : Nat) (ha : a∈x::row) : P a := by
          rcases List.mem_cons.mp ha with rfl|ha
          · exact xp a (by simp)
          · exact rp a ha
        have clear := (FrontierAnchoredGrid.clear_iff s cap x anchor row valid bound
          (subset hp row rp) preloaded fresh).mpr (subset hp (x::row) nextP)
        have bits : ((s.a32 >>> (2*cap)).testBit x=false ∧ (s.a31 >>> cap).testBit (2*x)=false) ∧
            s.a30.testBit (3*x)=false := by
          simpa only [FrontierAnchoredGrid.clear,Bool.not_eq_true',Bool.or_eq_false_iff] using clear
        let limit := capAt d anchor rank (depth+1)
        have above (a : Nat) (ha : a∈[last]) : a<x := List.mem_singleton.mp ha ▸ gt
        have bit := FrontierSearch.available_hit (fun _ => s.a32 >>> (2*cap)) limit [last] x xlimit above bits.1.1
        have val := FrontierSearch.at_bit
          (fun y => (s.a31 >>> cap).testBit (2*y) || s.a30.testBit (3*y) || decide (y=anchor) ||
            decide (cap<y) || run d cap anchor rank rest (depth+1) y (diverged || decide (y≠wanted))
              (FrontierCachedGrid.step s y (cap-y)))
          (limit.log2+1) 0 _ x (Nat.lt_of_le_of_lt xlimit Nat.lt_log2_self) bit
          (by simpa [run,atRank,limit] using checked)
        have boundsNext (a : Nat) (ha : a∈x::row) : a≤cap := by
          rcases List.mem_cons.mp ha with rfl|ha
          · exact xc
          · exact bound a ha
        have history (a : Nat) (ha : a∈x::row) : a≤x ∨ a=anchor := by
          rcases List.mem_cons.mp ha with rfl|ha
          · exact Or.inl (Nat.le_refl _)
          · exact oldNext a ha
        apply finish
        exact ih xs (x::row) (depth+1) x _ (FrontierCachedGrid.step s x (cap-x))
          (FrontierCachedGrid.step_matches s cap x row valid) boundsNext nextP supported history
          (List.mem_cons_of_mem x preloaded) tails tail
          (by simpa [bits.1.2,bits.2,other,Nat.not_lt.mpr xc] using val)


private theorem fits_of_bounds (d : Nat → Nat) (cap anchor rank : Nat) (xs : List Nat)
    (depth last : Nat) (ordered : (last::xs).Pairwise (· < ·))
    (h : ∀i (hi : i<xs.length), let x := xs[i];
      x≤cap ∧ x≤capAt d anchor rank (depth+i+1) ∧
        (if depth+i+1=rank then x=anchor else x≠anchor)) :
    Fits d cap anchor rank depth last xs := by
  induction xs generalizing depth last with
  | nil => trivial
  | cons x xs ih =>
    have first := h 0 (by simp)
    have body : x≤cap ∧ x≤capAt d anchor rank (depth+1) ∧
        (if depth+1=rank then x=anchor else x≠anchor) := by simpa using first
    refine ⟨(List.pairwise_cons.mp ordered).1 x (by simp),body.1,body.2.1,body.2.2,?_⟩
    apply ih (depth+1) x (List.pairwise_cons.mp ordered).2
    intro i hi
    have rest := h (i+1) (by simpa using hi)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

/-- A global optimum with a known first coordinate and a known equality
coordinate is covered by the anchored search on its remaining coordinates. -/
theorem indexed (d : Nat → Nat) (cap anchor : Nat) (k : Nat) (j : Fin (k+1))
    (target : List Nat) (len : target.length=k)
    (checked : run d cap anchor (j.val+1) target 1 0 false (FrontierCachedGrid.build cap [anchor,0])=true)
    (f : Fin (k+1) → Nat) (first : f 0=0) (fixed : f j=anchor)
    (strict : ∀i j,i<j → f i<f j) (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounded : ∀i, f i≤cap) (limits : ∀i, f i≤d (i.val+1)) :
    List.ofFn f=0::target := by
  let tail := List.ofFn (fun i : Fin k => f i.succ)
  have shape : List.ofFn f=0::tail := by rw [List.ofFn_succ,first]
  have inc : (List.ofFn f).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [List.getElem_ofFn] using strict ⟨i,by simpa only [List.length_ofFn] using hi⟩
      ⟨j,by simpa only [List.length_ofFn] using hj⟩ hij
  have fits : Fits d cap anchor (j.val+1) 1 0 tail := by
    apply fits_of_bounds _ _ _ _ _ _ _ (shape ▸ inc)
    intro i hi
    have ik : i<k := by simpa [tail] using hi
    let t := (⟨i,ik⟩ : Fin k).succ
    have ti : t.val=i+1 := rfl
    have coord : tail[i]=f t := by simp only [tail,List.getElem_ofFn,t]
    simp only [coord,Nat.add_comm 1 i]
    refine ⟨bounded t,?_,?_⟩
    · by_cases before : i+1+1<j.val+1
      · have lt : t<j := by change t.val<j.val; omega
        have small : f t≤anchor-1 := by have lower:=strict t j lt; omega
        simpa only [capAt,before,↓reduceIte,ti] using Nat.le_min.mpr ⟨limits t,small⟩
      · simpa only [capAt,before,↓reduceIte,ti] using limits t
    · by_cases atRank : i+1+1=j.val+1
      · have equal : t=j := Fin.ext (by omega)
        simpa only [atRank,↓reduceIte,equal] using fixed
      · have diff : t≠j := by intro eq; have vals := congrArg Fin.val eq; omega
        have neq : f t≠anchor := by
          rcases Nat.lt_or_gt_of_ne (fun eq => diff (Fin.ext eq)) with lt|lt
          · have a := strict t j lt; omega
          · have a := strict j t lt; omega
        simpa only [atRank,↓reduceIte] using neq
  have anchorCap := fixed ▸ bounded j
  have bound (a : Nat) (ha : a∈[anchor,0]) : a≤cap := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact anchorCap
    · exact Nat.zero_le _
  have rowP (a : Nat) (ha : a∈[anchor,0]) : ∃i,f i=a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨j,fixed⟩
    · exact ⟨0,first⟩
  have tailP (a : Nat) (ha : a∈tail) : ∃i,f i=a := by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp ha
    exact ⟨i.succ,eq⟩
  have old (a : Nat) (ha : a∈[anchor,0]) : a≤0 ∨ a=anchor := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp
  have ans := only hb d cap anchor (j.val+1) target tail [anchor,0] 1 0 false _
    (FrontierCachedGrid.build_matches _ _) bound rowP tailP old (by simp) (by simp [len,tail]) fits checked
  exact shape.trans (congrArg (List.cons 0) ans.2)

end Erdos41.FrontierAnchoredPath
#print axioms Erdos41.FrontierAnchoredPath.only
#print axioms Erdos41.FrontierAnchoredPath.indexed
