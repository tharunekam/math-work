import W51ForcedWordReduction

/-! Certify all period words for one fixed finite western seed. If
the current driving bit is black, only one choice of its successor can
avoid an immediate physical witness. A branch may discard all other
completions at this point. After p bits the forcing word is known and
the original natural-number evolution supplies the remaining tests. -/
namespace W51.ForcedWordTree

open W51.ForcedPacked W51.ForcedWordReduction

def gate (b : Bool) (n : Nat) (next : Bool) := b && (n.testBit 0 == next)

def WitnessAt (p z seed t : Nat) : Prop :=
  digit p z t=true ∧ cells (digit p z) seed t 0=digit p z (t+1)

private theorem gate_iff (p z seed t : Nat) :
    gate (digit p z t) (rows (digit p z) seed t) (digit p z (t+1))=true ↔ WitnessAt p z seed t := by
  simp only [gate,WitnessAt,cells,Bool.and_eq_true_iff,beq_iff_eq]

def tail (p z : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,t,n =>
    let b := digit p z t
    gate b n (digit p z (t+1)) || tail p z fuel (t+1) (tick b n)

theorem tail_iff (p z seed fuel t : Nat) :
    tail p z fuel t (rows (digit p z) seed t)=true ↔
      ∃ j, t≤j ∧ j<t+fuel ∧ WitnessAt p z seed j := by
  induction fuel generalizing t with
  | zero =>
    constructor
    · intro bad; cases bad
    · rintro ⟨j,lo,hi,_⟩; omega
  | succ fuel ih =>
    change (gate (digit p z t) (rows (digit p z) seed t) (digit p z (t+1)) ||
      tail p z fuel (t+1) (rows (digit p z) seed (t+1)))=true ↔ _
    rw [Bool.or_eq_true_iff,gate_iff,ih]
    constructor
    · rintro (here | ⟨j,lo,hi,hit⟩)
      · exact ⟨t,Nat.le_refl _,by omega,here⟩
      · exact ⟨j,by omega,by omega,hit⟩
    · rintro ⟨j,lo,hi,hit⟩
      by_cases atStart : j=t
      · subst j; exact Or.inl hit
      · exact Or.inr ⟨j,by omega,by omega,hit⟩

def appendBit (b : Bool) (a depth : Nat) := if b then 2^depth+a else a

def Fits (a z depth : Nat) : Prop :=
  a<2^depth ∧ ∀ j, j<depth → a.testBit j=z.testBit j

private theorem extend (a z depth : Nat) (fit : Fits a z depth) :
    Fits (appendBit (z.testBit depth) a depth) z (depth+1) := by
  obtain ⟨small,prior⟩ := fit
  have off := Nat.testBit_lt_two_pow small
  constructor
  · rw [Nat.pow_succ]
    cases z.testBit depth with
    | false => change a<2^depth*2; omega
    | true => change 2^depth+a<2^depth*2; omega
  · intro j hj
    by_cases less : j<depth
    · cases value : z.testBit depth with
      | false => exact prior j less
      | true =>
        change (2^depth+a).testBit j=z.testBit j
        rw [Nat.testBit_two_pow_add_gt less,prior j less]
    · have eq : j=depth := by omega
      subst j
      cases value : z.testBit depth with
      | false => exact off
      | true =>
        change (2^depth+a).testBit depth=true
        rw [Nat.testBit_two_pow_add_eq,off] <;> rfl

private theorem full_word (a z depth : Nat) (fit : Fits a z depth) (bounded : z<2^depth) : a=z := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j<depth
  · exact fit.2 j small
  · have powers : 2^depth≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit.1 powers),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded powers)]

def search (p finalTicks : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0,t,z,n,_ => if z=0 then true else tail p z finalTicks t n
  | left+1,t,z,n,b =>
    let next := tick b n
    (gate b n false || search p finalTicks left (t+1) z next false) &&
    (gate b n true || search p finalTicks left (t+1) (2^(t+1)+z) next true)

private theorem branch (p f left t a n : Nat) (b c : Bool)
    (checked : search p f (left+1) t a n b=true) :
    (gate b n c || search p f left (t+1) (appendBit c a (t+1)) (tick b n) c)=true := by
  obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp checked
  cases c
  · exact off
  · exact on

theorem search_sound (p z seed f : Nat) (nonzero : 0<z) (size : z<2^p)
    (left t a : Nat) (length : t+1+left=p) (fits : Fits a z (t+1))
    (checked : search p f left t a (rows (digit p z) seed t) (digit p z t)=true) :
    ∃ j, t≤j ∧ j<t+left+f ∧ WitnessAt p z seed j := by
  induction left generalizing t a with
  | zero =>
    have exactLength : t+1=p := by omega
    have code := full_word a z (t+1) fits (by rwa [exactLength])
    subst a
    have tested : tail p z f t (rows (digit p z) seed t)=true := by
      simpa only [search,if_neg (Nat.ne_of_gt nonzero)] using checked
    simpa only [Nat.add_zero] using (tail_iff p z seed f t).mp tested
  | succ left ih =>
    let c := digit p z (t+1)
    have follows := branch p f left t a (rows (digit p z) seed t) (digit p z t) c checked
    rcases Bool.or_eq_true_iff.mp follows with here | later
    · exact ⟨t,Nat.le_refl _,by omega,(gate_iff p z seed t).mp here⟩
    · have nextBit : c=z.testBit (t+1) := by
        change z.testBit ((t+1)%p)=_
        rw [Nat.mod_eq_of_lt (by omega)]
      have fit : Fits (appendBit c a (t+1)) z (t+1+1) := by
        rw [nextBit]; exact extend _ _ _ fits
      obtain ⟨j,lo,hi,hit⟩ := ih (t+1) (appendBit c a (t+1)) (by omega) fit later
      exact ⟨j,by omega,by omega,hit⟩

/-- A word of period p starts at age zero. The final test segment
begins at p-1, once every bit of the encoded forcing word is known. -/
def check (p seed finalTicks : Nat) :=
  search p finalTicks (p-1) 0 0 seed false && search p finalTicks (p-1) 0 1 seed true

theorem complete_words (p seed finalTicks : Nat) (positive : 0<p)
    (ok : check p seed finalTicks=true) (w : Nat → Bool)
    (periodic : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) :
    ∃ t, t<p-1+finalTicks ∧ w t=true ∧ cells w seed t 0=w (t+1) := by
  obtain ⟨z,nonzero,size,repr⟩ := encoded_nonwhite w p positive periodic black
  have start : digit p z 0=z.testBit 0 := by simp [digit]
  have fit0 : Fits 0 z 0 := ⟨by decide,fun j h => False.elim (by omega)⟩
  have bits := extend 0 z 0 fit0
  have both := Bool.and_eq_true_iff.mp ok
  have checked : search p finalTicks (p-1) 0 (appendBit (z.testBit 0) 0 0)
      (rows (digit p z) seed 0) (digit p z 0)=true := by
    rw [start]
    cases b : z.testBit 0
    · exact both.1
    · exact both.2
  obtain ⟨t,_,early,hit⟩ := search_sound p z seed finalTicks nonzero size
    (p-1) 0 (appendBit (z.testBit 0) 0 0) (by omega) bits checked
  rw [WitnessAt,repr] at hit
  exact ⟨t,by omega,hit⟩

/-- The upper check covers all nonwhite words. The recorded word
also fails every earlier test and hits precisely at the claimed age. -/
def Certified (p seed age z : Nat) : Prop :=
  0<p ∧ 0<z ∧ z<2^p ∧ p-1≤age ∧ check p seed (age+1-(p-1))=true ∧
    tail p z age 0 seed=false ∧
    gate (digit p z age) (rows (digit p z) seed age) (digit p z (age+1))=true

instance (p seed age z : Nat) : Decidable (Certified p seed age z) := by
  unfold Certified
  infer_instance

theorem exact_case (p seed age z : Nat) (certificate : Certified p seed age z) :
    (∀ w : Nat → Bool, (∀ t, w (t+p)=w t) → (∃ t, w t=true) →
      ∃ t, t≤age ∧ w t=true ∧ cells w seed t 0=w (t+1)) ∧
      0<z ∧ z<2^p ∧ WitnessAt p z seed age ∧ ∀ t, t<age → ¬WitnessAt p z seed t := by
  obtain ⟨positive,nonzero,size,late,checked,noEarlier,hit⟩ := certificate
  refine ⟨?_,nonzero,size,(gate_iff p z seed age).mp hit,?_⟩
  · intro w periodic black
    obtain ⟨t,before,atBlack,read⟩ := complete_words p seed _ positive checked w periodic black
    exact ⟨t,by omega,atBlack,read⟩
  · intro t early witness
    have found := (tail_iff p z seed age 0).mpr ⟨t,Nat.zero_le _,by omega,witness⟩
    change tail p z age 0 seed=true at found
    rw [noEarlier] at found
    cases found

#print axioms exact_case
#print axioms tail_iff
#print axioms search_sound
#print axioms complete_words
end W51.ForcedWordTree
