import AffineMarks

namespace Green14Direct

def blankAffine : AffineMarks := ⟨0,0,0,0,0⟩

theorem blankAffine_valid (c : Nat → Bool) : blankAffine.Valid c := by
  constructor <;> intros <;> simp [blankAffine] at *

def noteBlue (s : AffineMarks) (p : Nat) : AffineMarks :=
  {s with blue := s.blue ||| 2^p}

theorem noteBlue_valid {c : Nat → Bool} {s : AffineMarks} (good : s.Valid c)
    {p : Nat} (color : c p=false) : (noteBlue s p).Valid c := by
  refine ⟨good.mirror,good.twice,good.evens,good.odds,?_⟩
  intro q bound hit
  change (s.blue ||| 2^p).testBit q=true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with old | fresh
  · exact good.blue q bound old
  · have same : p=q := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using fresh
    exact same ▸ color

def affinePins : List (Fin 218 × Bool) → AffineMarks
  | [] => blankAffine
  | (p,true)::xs => affineRed (affinePins xs) p.val
  | (p,false)::xs => noteBlue (affinePins xs) p.val

theorem affinePins_valid {c : Nat → Bool} (nr : NoRedTriples c)
    (pins : List (Fin 218 × Bool)) (good : agrees c pins) : (affinePins pins).Valid c := by
  induction pins with
  | nil => exact blankAffine_valid c
  | cons pv xs ih =>
    rcases pv with ⟨p,v⟩
    have tail := ih (fun pc h => good pc (List.mem_cons_of_mem _ h))
    have first := good (p,v) (by simp)
    cases v with
    | false => exact noteBlue_valid tail first
    | true => exact affineRed_valid nr tail p.isLt first

def runBits (row : BoardRow) : List Nat → Nat
  | [] => 0
  | i::is => 2^(row.start+i*row.distance) ||| runBits row is

theorem runBits_hit (row : BoardRow) (is : List Nat) {i : Nat}
    (inside : i∈is) : (runBits row is).testBit (row.start+i*row.distance)=true := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    simp only [runBits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp inside with same | rest
    · subst j
      exact Or.inl (by simp [Nat.testBit_two_pow])
    · exact Or.inr (ih rest)

structure AffineRow extends BoardRow where
  mask : Nat
  certified : mask=runBits toBoardRow (List.range 15)

def marked (s : AffineMarks) (row : AffineRow) (escape : Nat) : Bool :=
  ((s.blue ||| escape) &&& row.mask)==row.mask

theorem surviving {c : Nat → Bool} (nb : NoBlueRuns c) {s : AffineMarks}
    (good : s.Valid c) (row : AffineRow) (escape : Nat)
    (hit : marked s row escape = true) : ∃ x, escape.testBit x=true ∧ c x=true := by
  obtain ⟨i,red⟩ := nb row.start row.distance row.positive row.inside
  let x := row.start+i.val*row.distance
  have inMask : row.mask.testBit x = true := by
    rw [row.certified]
    exact runBits_hit _ _ (List.mem_range.mpr i.isLt)
  have bound : x<218 := by
    have mul := Nat.mul_le_mul_right row.distance (Nat.le_of_lt_succ i.isLt)
    have stop := row.inside
    dsimp [x]
    omega
  have eq : (s.blue ||| escape) &&& row.mask = row.mask := beq_iff_eq.mp hit
  have both := congrArg (fun m : Nat => m.testBit x) eq
  change (((s.blue ||| escape) &&& row.mask).testBit x) = row.mask.testBit x at both
  simp only [Nat.testBit_and,Nat.testBit_or,inMask,Bool.and_true,Bool.or_eq_true] at both
  rcases both with known | emitted
  · exact False.elim (Bool.noConfusion ((good.blue x bound known).symm.trans red))
  · exact ⟨x,emitted,red⟩

inductive AffineTrace
  | empty (row : AffineRow)
  | force (row : AffineRow) (point : Fin 218) (next : AffineTrace)
  | branch (point : Fin 218) (yes no : AffineTrace)

def AffineTrace.check : AffineTrace → AffineMarks → Bool
  | .empty row,s => marked s row 0
  | .force row p next,s => marked s row (2^p.val) && next.check (affineRed s p.val)
  | .branch p yes no,s => yes.check (affineRed s p.val) && no.check (noteBlue s p.val)

theorem AffineTrace.sound {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (t : AffineTrace) (s : AffineMarks) (valid : s.Valid c) (worked : t.check s=true) : False := by
  induction t generalizing s with
  | empty row =>
    obtain ⟨x,h,_⟩ := surviving nb valid row 0 worked
    simp at h
  | force row p next ih =>
    rw [AffineTrace.check,Bool.and_eq_true] at worked
    obtain ⟨x,hit,color⟩ := surviving nb valid row _ worked.1
    have eq : p.val=x := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hit
    exact ih _ (affineRed_valid nr valid p.isLt (eq ▸ color)) worked.2
  | branch p yes no left right =>
    rw [AffineTrace.check,Bool.and_eq_true] at worked
    cases eq : c p.val with
    | true => exact left _ (affineRed_valid nr valid p.isLt eq) worked.1
    | false => exact right _ (noteBlue_valid valid eq) worked.2

theorem affine_solves (pins : List (Fin 218 × Bool)) (t : AffineTrace)
    (proof : t.check (affinePins pins)=true) : SolvedPins pins := by
  intro c nr nb fit
  exact t.sound nr nb _ (affinePins_valid nr pins fit) proof

def AffineRefutes (s : AffineMarks) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → s.Valid c → False

theorem affineEmpty (s : AffineMarks) (row : AffineRow)
    (done : marked s row 0=true) : AffineRefutes s := by
  intro c nr nb good
  exact AffineTrace.sound nr nb (.empty row) s good done

theorem affineForce (s : AffineMarks) (row : AffineRow) (p : Fin 218)
    (done : marked s row (2^p.val)=true) (next : AffineRefutes (affineRed s p.val)) :
    AffineRefutes s := by
  intro c nr nb good
  obtain ⟨q,flag,color⟩ := surviving nb good row _ done
  have eq : p.val=q := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using flag
  exact next c nr nb (affineRed_valid nr good p.isLt (eq ▸ color))

theorem affineBranch (s : AffineMarks) (p : Fin 218)
    (yes : AffineRefutes (affineRed s p.val)) (no : AffineRefutes (noteBlue s p.val)) :
    AffineRefutes s := by
  intro c nr nb good
  cases eq : c p.val with
  | true => exact yes c nr nb (affineRed_valid nr good p.isLt eq)
  | false => exact no c nr nb (noteBlue_valid good eq)

theorem originalAffine (pins : List (Fin 218 × Bool)) (root : AffineRefutes (affinePins pins)) :
    SolvedPins pins := by
  intro c nr nb fit
  exact root c nr nb (affinePins_valid nr pins fit)

#print axioms originalAffine
#print axioms affine_solves
end Green14Direct
