module
prelude
public import Init

@[expose] public section
namespace Erdos41.DigitProgramWidth

universe u v w
variable {W : Type u} {Q : Type v} {D : Type w}

/-- Deterministic transitions on a fixed digit position and the prefix/suffix
exchange property of accepted words visiting the same state. Prefix and suffix
are the integer contributions on complementary sets of digit positions. -/
structure Program (W : Type u) (Q : Type v) (D : Type w) where
  length : Nat
  value : W → Nat
  state : Nat → W → Q
  digit : Nat → W → D
  pre : Nat → W → Nat
  suf : Nat → W → Nat
  split : ∀ i x, value x = pre i x + suf i x
  start : ∀ x, pre 0 x = 0
  terminal : ∀ x y, pre length x = pre length y → x = y
  glue : ∀ i x y, pre i x = pre i y → suf i x = suf i y → x = y
  transition : ∀ i x y, state i x = state i y → digit i x = digit i y →
    state (i+1) x = state (i+1) y
  appendDigit : ∀ i x y, pre i x = pre i y → digit i x = digit i y →
    pre (i+1) x = pre (i+1) y
  exchange : ∀ i x y, state i x = state i y →
    ∃ z, pre i z = pre i x ∧ suf i z = suf i y

def Sidon (P : Program W Q D) : Prop :=
  ∀ a b c d, P.value a + P.value b = P.value c + P.value d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def PrefixUnique (P : Program W Q D) (i : Nat) (x : W) : Prop :=
  ∀ y, P.state i y = P.state i x → P.pre i y = P.pre i x

def SuffixUnique (P : Program W Q D) (i : Nat) (x : W) : Prop :=
  ∀ y, P.state i y = P.state i x → P.suf i y = P.suf i x

private theorem rectangle (P : Program W Q D) (h : Sidon P) (i : Nat) (x y : W)
    (same : P.state i x = P.state i y) :
    P.pre i x=P.pre i y ∨ P.suf i x=P.suf i y := by
  obtain ⟨a,ap,asf⟩:=P.exchange i x y same
  obtain ⟨b,bp,bsf⟩:=P.exchange i y x same.symm
  have sum : P.value x+P.value y=P.value a+P.value b := by
    rw [P.split i x,P.split i y,P.split i a,P.split i b,ap,asf,bp,bsf]
    omega
  rcases h x y a b sum with hxy|hxy
  · exact Or.inr ((congrArg (P.suf i) hxy.1).trans asf)
  · exact Or.inl ((congrArg (P.pre i) hxy.1).trans bp)

theorem cut (P : Program W Q D) (h : Sidon P) (i : Nat) (x : W) :
    PrefixUnique P i x ∨ SuffixUnique P i x := by
  classical
  by_cases hp : PrefixUnique P i x
  · exact Or.inl hp
  · right
    have ex : ∃ y, P.state i y=P.state i x ∧ P.pre i y≠P.pre i x := by
      apply Classical.byContradiction
      intro no
      apply hp
      intro y sy
      apply Classical.byContradiction
      intro py
      exact no ⟨y,sy,py⟩
    obtain ⟨y,sy,py⟩:=ex
    have sameS := (rectangle P h i y x sy).resolve_left py
    intro z sz
    rcases rectangle P h i z x sz with pz|ez
    · exact ((rectangle P h i z y (sz.trans sy.symm)).resolve_left
        (fun e => py (e.symm.trans pz))).trans sameS
    · exact ez

private theorem boundary (A : Nat → Prop) (a : A 0) (m : Nat) :
    A m ∨ ∃ j, j<m ∧ A j ∧ ¬ A (j+1) := by
  classical
  induction m with
  | zero => exact Or.inl a
  | succ m ih =>
    by_cases last : A (m+1)
    · exact Or.inl last
    · right
      rcases ih with prev|⟨j,hj,u,v⟩
      · exact ⟨m,Nat.lt_succ_self m,prev,last⟩
      · exact ⟨j,Nat.lt_trans hj (Nat.lt_succ_self m),u,v⟩

abbrev Label (P : Program W Q D) := Sum Q (Fin P.length × Q × D)

def identifies (P : Program W Q D) (x : W) : Label P → Prop
  | .inl s => P.state P.length x=s ∧ PrefixUnique P P.length x
  | .inr (j,s,a) => P.state j.val x=s ∧ P.digit j.val x=a ∧
      PrefixUnique P j.val x ∧ ¬ PrefixUnique P (j.val+1) x

private theorem exists_label (P : Program W Q D) (x : W) :
    ∃ l : Label P, identifies P x l := by
  have init : PrefixUnique P 0 x := fun y _ => (P.start y).trans (P.start x).symm
  rcases boundary (fun i => PrefixUnique P i x) init P.length with last|⟨j,hj,hpre,hn⟩
  · exact ⟨.inl (P.state P.length x),rfl,last⟩
  · exact ⟨.inr (⟨j,hj⟩,P.state j x,P.digit j x),rfl,rfl,hpre,hn⟩

private theorem unique_label (P : Program W Q D) (h : Sidon P) (l : Label P) (x y : W)
    (hx : identifies P x l) (hy : identifies P y l) : x=y := by
  cases l with
  | inl s => exact P.terminal x y (hy.2 x (hx.1.trans hy.1.symm))
  | inr t =>
    obtain ⟨j,s,a⟩:=t
    obtain ⟨sx,dx,_,hnx⟩:=hx
    obtain ⟨sy,dy,py,_⟩:=hy
    have same:=sx.trans sy.symm
    have dig:=dx.trans dy.symm
    have pNext:=P.appendDigit j.val x y (py x same) dig
    have sNext:=P.transition j.val x y same dig
    have one:= (cut P h (j.val+1) x).resolve_left hnx
    exact P.glue (j.val+1) x y pNext (one y sNext.symm).symm

/-- Accepted Sidon words inject into final states and labeled edges. For
w states and b digits the codomain has cardinality w + length*w*b. -/
theorem injection (P : Program W Q D) (h : Sidon P) :
    ∃ f : W → Label P, ∀ x y, f x=f y → x=y := by
  classical
  let f:=fun x => Classical.choose (exists_label P x)
  have spec : ∀ x, identifies P x (f x) := fun x => Classical.choose_spec (exists_label P x)
  refine ⟨f,?_⟩
  intro x y eq
  exact unique_label P h (f y) x y (eq ▸ spec x) (spec y)

end Erdos41.DigitProgramWidth
#print axioms Erdos41.DigitProgramWidth.injection
