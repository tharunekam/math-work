import RealRootCoverUniqueness

namespace Erdos132.RealRootCover

def atIndex {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a::_, 0 => some a
  | _::p, i+1 => atIndex p i

private theorem at_mem {α : Type} {v : α} (p : List α) (i : Nat)
    (h : atIndex p i=some v) : v ∈ p := by
  induction p generalizing i with
  | nil => cases i <;> simp [atIndex] at h
  | cons a p ih =>
    cases i with
    | zero => have e : a=v := Option.some.inj h; cases e; exact .head _
    | succ i => exact .tail _ (ih i h)

private theorem carrier_zero (x : ℝ) (positive : 0<x) (nonunit : x ≠ 1)
    (g : Coeffs) (fs qs : List Coeffs) (ok : dividesAll g fs qs=true)
    (f : Coeffs) (member : f ∈ fs) (root : val x f=0) : val x g=0 := by
  induction fs generalizing qs with
  | nil => simp at member
  | cons p fs ih =>
    cases qs with
    | nil => simp [dividesAll] at ok
    | cons q qs =>
      obtain ⟨eqs,next⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp member with same | other
      · subst p
        have eq := val_agree x _ _ eqs
        rw [val_mul,val_power,val_mul,root,zero_mul] at eq
        have boundary : val x [0,-1,1] = x*(x-1) := by
          simp [val] <;> ring
        rw [boundary] at eq
        by_contra bad
        exact (pow_ne_zero _ (mul_ne_zero bad
          (mul_ne_zero (ne_of_gt positive) (sub_ne_zero.mpr nonunit)))) eq.symm
      · exact ih qs next other

private theorem root_flag (x : ℝ) (den lo hi : Int)
    (left : (lo : ℝ) ≤ den*x) (right : den*x < (hi : ℝ))
    (fs : List Coeffs) (flags : List Int) (ok : flagCheck den lo hi fs flags=true)
    (slot : Nat) (f : Coeffs) (hit : atIndex fs slot=some f) (root : val x f=0) :
    atIndex flags slot=some 0 := by
  induction fs generalizing flags slot with
  | nil => cases slot <;> simp [atIndex] at hit
  | cons p fs ih =>
    cases flags with
    | nil => simp [flagCheck] at ok
    | cons s ss =>
      obtain ⟨flag,more⟩ := Bool.and_eq_true_iff.mp ok
      cases slot with
      | zero =>
        have eq : p=f := Option.some.inj hit
        rcases Bool.or_eq_true_iff.mp flag with a | b
        · have hz : s=0 := by simpa using a
          simp [atIndex,hz]
        · exact False.elim (gap_nonzero x p den lo hi s left right b (eq.symm ▸ root))
      | succ slot => exact ih ss more slot hit

/-- Every positive nonunit root of its indexed squared-length polynomial lies
in one of the allowed intervals certified for that particular hue. -/
theorem root_in_allowed_bay (p : Packet) (grade : valid p=true)
    (slot : Nat) (f : Coeffs) (hit : atIndex p.inputs slot=some f)
    (x : ℝ) (positive : 0<x) (nonunit : x≠1) (root : val x f=0) :
    ∃ c ∈ p.cells, c.isBay=true ∧ (c.lo : ℝ) ≤ p.den*x ∧
      p.den*x < (c.hi : ℝ) ∧ atIndex c.exclusions slot=some 0 := by
  obtain ⟨divisors,cover⟩ := Bool.and_eq_true_iff.mp grade
  obtain ⟨positiveDen,identities⟩ := Bool.and_eq_true_iff.mp divisors
  obtain ⟨cells,last⟩ := Bool.and_eq_true_iff.mp cover
  have hd : (0:Int)<p.den := of_decide_eq_true positiveDen
  have gv := carrier_zero x positive nonunit p.carrier p.inputs p.quotients identities f
    (at_mem _ _ hit) root
  have locate (cs : List Cell) (start : Int) (valid : partition p start cs=true)
      (left : (start : ℝ) ≤ p.den*x) :
      ∃ c ∈ cs, c.isBay=true ∧ (c.lo : ℝ) ≤ p.den*x ∧
        p.den*x < (c.hi : ℝ) ∧ atIndex c.exclusions slot=some 0 := by
    induction cs generalizing start with
    | nil =>
      have eq : start=p.cutoff := of_decide_eq_true valid
      exact False.elim (tail_nonzero x p.carrier p.den p.cutoff p.tailSign (eq ▸ left) last gv)
    | cons c cs ih =>
      obtain ⟨head,next⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨beg,checked⟩ := Bool.and_eq_true_iff.mp head
      have eq : start=c.lo := of_decide_eq_true beg
      have lower : (c.lo : ℝ) ≤ p.den*x := eq ▸ left
      by_cases right : p.den*x < (c.hi : ℝ)
      · have mode := (Bool.and_eq_true_iff.mp checked).2
        cases hbay : c.isBay with
        | false =>
          have gapGrade : gap p.carrier p.den c.lo c.hi c.sign=true := by
            simpa [hbay] using mode
          exact False.elim (gap_nonzero x p.carrier p.den c.lo c.hi c.sign lower right gapGrade gv)
        | true =>
          have both : (uniqueGuard p.carrier p.den c.lo c.hi &&
              flagCheck p.den c.lo c.hi p.inputs c.exclusions) = true := by
            simpa [hbay] using mode
          exact ⟨c,.head _,hbay,lower,right,root_flag x p.den c.lo c.hi lower right
            p.inputs c.exclusions (Bool.and_eq_true_iff.mp both).2 slot f hit root⟩
      · obtain ⟨b,hb,bay,low,high,flag⟩ := ih c.hi next (le_of_not_gt right)
        exact ⟨b,.tail _ hb,bay,low,high,flag⟩
  apply locate p.cells 0 cells
  have denpos : (0:ℝ) < p.den := by exact_mod_cast hd
  simpa using (mul_nonneg denpos.le positive.le)


theorem carrier_of_input (p : Packet) (grade : valid p=true) (slot : Nat) (f : Coeffs)
    (hit : atIndex p.inputs slot=some f) (x : ℝ) (positive : 0<x) (nonunit : x ≠ 1)
    (root : val x f=0) : val x p.carrier=0 :=
  carrier_zero x positive nonunit p.carrier p.inputs p.quotients
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grade).1).2 f (at_mem _ _ hit) root

theorem roots_in_same_bay (p : Packet) (grade : valid p=true) (c : Cell)
    (member : c ∈ p.cells) (bay : c.isBay=true) (x y : ℝ)
    (hx : Holds (c.lo,c.hi) ((p.den : ℝ)*x))
    (hy : Holds (c.lo,c.hi) ((p.den : ℝ)*y))
    (zx : val x p.carrier=0) (zy : val y p.carrier=0) : x=y := by
  have extract (cs : List Cell) (start : Int) (checked : partition p start cs=true)
      (mem : c ∈ cs) : cellCheck p c=true := by
    induction cs generalizing start with
    | nil => simp at mem
    | cons a cs ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp mem with e | e
      · exact e.symm ▸ (Bool.and_eq_true_iff.mp head).2
      · exact ih a.hi tail e
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp grade
  have denPos : 0<p.den := of_decide_eq_true (Bool.and_eq_true_iff.mp left).1
  have cc := extract p.cells 0 (Bool.and_eq_true_iff.mp right).1 member
  obtain ⟨bounds,mode⟩ := Bool.and_eq_true_iff.mp cc
  have both : (uniqueGuard p.carrier p.den c.lo c.hi &&
      flagCheck p.den c.lo c.hi p.inputs c.exclusions)=true := by simpa [bay] using mode
  exact unique_on_bay p.carrier p.den c.lo c.hi denPos (of_decide_eq_true bounds).1
    (Bool.and_eq_true_iff.mp both).1 x y hx hy zx zy

end Erdos132.RealRootCover
#print axioms Erdos132.RealRootCover.root_in_allowed_bay
