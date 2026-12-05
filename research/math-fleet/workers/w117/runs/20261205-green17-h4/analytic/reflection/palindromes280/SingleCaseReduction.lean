import CanonicalMirror280
namespace Green17Mirror280
open Green17Dyadic

def representative (n : Nat) := min n (277-n)
def caseColor (h : Nat) (left : Bool) (f : Nat → Bool) (n : Nat) : Bool :=
  if n=278 then true else if n=h then left else if n=277-h then !left else f (representative n)

def excludedCase (h a d : Nat) (left : Bool) : Prop :=
  ∀ f : Nat → Bool,
    (∀ t : Fin 17, representative (a+t.val*d)≠h → f (representative (a+t.val*d))=false) →
    ¬(NoAP 279 2 (caseColor h left f) true ∧ NoAP 279 16 (caseColor h left f) false)

private theorem equal_on_279 {p : Bool} {m : Nat} {f g : Nat → Bool}
    (same : ∀i, i<279 → f i=g i) (free : NoAP 279 m f p) : NoAP 279 m g p := by
  intro a d hd fit mono
  apply free a d hd fit
  intro t
  have bound : t.val*d≤m*d := Nat.mul_le_mul_right d (by have := t.isLt;omega)
  rw [same _ (by omega)]
  exact mono t

theorem at_most_one_reduction (hu : reflected.Unsat)
    (finiteCases : ∀ (h : Fin 139) (a d : Nat), 0<d → a+16*d<278 →
      (∃ i : Fin 17, a+i.val*d=h.val) → (∃ j : Fin 17, a+j.val*d=277-h.val) →
      ∀ left : Bool, excludedCase h.val a d left)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) (h : Fin 139)
    (sole : ∀ i, i<278 → bit r i ≠ bit r (277-i) → i=h.val ∨ i=277-h.val) :
    Conclusion r := by
  classical
  by_contra bad
  obtain ⟨a,d,hd,fit,gap,i,j,_,ir,ib,jb,jr⟩ := oriented_gap hu r hr hb bad
  let x := a+i.val*d
  let y := a+j.val*d
  have il : i.val*d≤16*d := Nat.mul_le_mul_right d (by have := i.isLt;omega)
  have jl : j.val*d≤16*d := Nat.mul_le_mul_right d (by have := j.isLt;omega)
  have xi : x=h.val ∨ x=277-h.val := sole x (by dsimp [x];omega) (by dsimp [x];simp [ir,ib])
  have yi : y=h.val ∨ y=277-h.val := sole y (by dsimp [y];omega) (by dsimp [y];simp [jb,jr])
  have xx : bit r x=true := ir
  have yy : bit r y=false := jb
  have ne : x≠y := by intro eq; rw [eq,yy] at xx;contradiction
  have both : (∃k : Fin 17, a+k.val*d=h.val) ∧ (∃k : Fin 17, a+k.val*d=277-h.val) := by
    rcases xi with e|e <;> rcases yi with v|v
    · exact False.elim (ne (e.trans v.symm))
    · exact ⟨⟨i,e⟩,⟨j,v⟩⟩
    · exact ⟨⟨j,v⟩,⟨i,e⟩⟩
    · exact False.elim (ne (e.trans v.symm))
  have diff : bit r h.val ≠ bit r (277-h.val) := by
    rcases xi with e|e
    · have mx : bit r (277-x)=false := ib
      rw [e] at xx mx
      simp [xx,mx]
    · have mx : bit r (277-x)=false := ib
      rw [e] at xx mx
      rw [show 277-(277-h.val)=h.val by have := h.isLt;omega] at mx
      simp [xx,mx]
  have agreed (n : Nat) (hn : n<278) (l : n≠h.val) (q : n≠277-h.val) :
      bit r n=bit r (277-n) := by
    by_contra neq
    exact (sole n hn neq).elim l q
  have offFiber (n : Nat) (hn : n<278) (q : representative n≠h.val) :
      bit r n=bit r (277-n) := by
    apply agreed n hn
    · intro e;apply q;subst n;simp [representative,Nat.min_eq_left (by have := h.isLt;omega : h.val≤277-h.val)]
    · intro e;apply q;subst n
      simp [representative,show 277-(277-h.val)=h.val by have := h.isLt;omega,
        Nat.min_eq_right (by have := h.isLt;omega : h.val≤277-h.val)]
  let f := bit r
  apply finiteCases h a d hd fit both.1 both.2 (f h.val) f
  · intro t off
    let n:=a+t.val*d
    have tl : t.val*d≤16*d := Nat.mul_le_mul_right d (by have := t.isLt;omega)
    have eq := offFiber n (by dsimp [n];omega) off
    have onlyBlue : bit r n=false := by
      have cg : common r n=false := gap t
      simpa [common,←eq] using cg
    change bit r (min n (277-n))=false
    rcases Nat.le_total n (277-n) with lo|hi
    · simpa only [Nat.min_eq_left lo] using onlyBlue
    · simpa only [Nat.min_eq_right hi,←eq] using onlyBlue
  · have same (n : Nat) (hn : n<279) : extend f true n=caseColor h.val (f h.val) f n := by
      by_cases atEnd : n=278
      · simp [extend,caseColor,atEnd]
      by_cases atLeft : n=h.val
      · simp [extend,caseColor,atEnd,atLeft]
      by_cases atRight : n=277-h.val
      · have opposite : f (277-h.val)=!(f h.val) := by
          dsimp [f]
          cases a0 : bit r h.val <;> cases a1 : bit r (277-h.val) <;> simp_all
        simp [extend,caseColor,atEnd,atLeft,atRight,opposite]
      have eq := agreed n (by omega) atLeft atRight
      rcases Nat.le_total n (277-n) with lo|hi
      · simp [extend,caseColor,atEnd,atLeft,atRight,representative,Nat.min_eq_left lo]
      · simpa [extend,caseColor,atEnd,atLeft,atRight,representative,Nat.min_eq_right hi,f] using eq
    constructor
    · apply equal_on_279 same
      apply extend_safe 2 f true true (fun a d hd lim => hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim)
      right
      rintro ⟨dd,dp,lim,red⟩
      apply bad
      exact ⟨⟨dd,by omega⟩,dp,fun t => red t.val t.isLt⟩
    · apply equal_on_279 same
      exact extend_safe 16 f false true (fun a d hd lim => hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim) (Or.inl (by decide))

#print axioms at_most_one_reduction
end Green17Mirror280
