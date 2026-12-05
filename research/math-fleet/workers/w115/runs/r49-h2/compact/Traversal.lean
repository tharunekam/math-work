import Phantom

namespace W115Phantom

/-- Only a verified proper divisor may remove a candidate. -/
def possiblePrime (t : Nat → List Nat) (q : Nat) : Bool :=
  decide (q ≠ z) && (t q).all fun f => decide (¬(1 < f ∧ f < q ∧ q % f = 0))

theorem possiblePrime_of_prime {q : Nat} (p : q.Prime) (hz : q ≠ z) (t : Nat → List Nat) :
    possiblePrime t q = true := by
  simp only [possiblePrime, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hz, ?_⟩
  intro f _ h
  obtain ⟨hlo, hhi, hmod⟩ := h
  rcases (Nat.dvd_prime p).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- Enumerate the powers of two only in the relevant interval. -/
def rowValues (v l : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 =>
    let u := 2^(b+1)*v
    if u ≤ l then [] else (u-1) :: rowValues v l b

theorem mem_rowValues {v l b B : Nat} (hb : 0 < b) (hB : b ≤ B) (lo : l < 2^b*v) :
    2^b*v-1 ∈ rowValues v l B := by
  induction B with
  | zero => omega
  | succ B ih =>
    have mono : 2^b*v ≤ 2^(B+1)*v :=
      Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) hB)
    have hgt : ¬2^(B+1)*v ≤ l := by omega
    rw [rowValues, if_neg hgt]
    by_cases e : b = B+1
    · exact List.mem_cons.mpr (Or.inl (by rw [e]))
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

def possibleValues (t : Nat → List Nat) (rs : List Nat) (l h : Nat) : List Nat :=
  ((boundedProducts h rs).flatMap fun d =>
    (List.range (rowCount h)).flatMap fun j =>
      let v := z^j*d
      if 2*v ≤ h then rowValues v l ((h/v).log2) else []).filter (possiblePrime t)

theorem mem_possibleValues (t : Nat → List Nat) {rs : List Nat} {l h y b j d : Nat}
    (cut : h ≤ z^(rowCount h)) (p : y.Prime) (hz : y ≠ z)
    (hl : l ≤ y) (hh : y < h) (hd : d ∈ subproducts rs) (hp : 0 < d)
    (hb : 0 < b) (eqn : y+1 = 2^b*z^j*d) :
    y ∈ possibleValues t rs l h := by
  have htwo : 2 ≤ 2^b := by
    simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ b by omega)
  have e : 2^b*(z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have vz : 0 < z^j := Nat.pow_pos (by decide : 0 < z)
  have vp := Nat.mul_pos vz hp
  have limv : 2*(z^j*d) ≤ h :=
    (Nat.mul_le_mul_right _ htwo).trans (by omega)
  have limd : 2*d ≤ h :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d vz)).trans limv
  have jbd : j < rowCount h := by
    by_contra! bad
    have e1 := (Nat.pow_le_pow_right (n:=z) (by decide) bad)
    have e2 := Nat.le_mul_of_pos_right (z^j) hp
    omega
  have hbd : 2^b ≤ h/(z^j*d) := (Nat.le_div_iff_mul_le vp).mpr (by omega)
  have logb : b ≤ (h/(z^j*d)).log2 :=
    (Nat.le_log2 (lt_of_lt_of_le (Nat.two_pow_pos _) hbd).ne').mpr hbd
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨d,boundedProducts_complete rs hd limd hp,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr jbd,?_⟩⟩,possiblePrime_of_prime p hz t⟩
  simp only [if_pos limv]
  simpa [e] using mem_rowValues hb logb (show l < 2^b*(z^j*d) by omega)

structure SearchState where
  roots : List Nat
  num : Nat
  den : Nat
  low : Nat
  deriving DecidableEq

def rootState : SearchState := ⟨[],1,1,3⟩

def childState (s : SearchState) (y : Nat) : SearchState :=
  ⟨takeRoots s.roots y, s.num*(y+1), s.den*y, y+1⟩

def StateHolds (I : List Nat → Nat → Nat → Nat → Prop) (s : SearchState) : Prop :=
  I s.roots s.num s.den s.low

/-- Use the first tail estimate whose geometric rows cover twice the cutoff. -/
def horizon (w : Window) (s : SearchState) : Nat :=
  let numerator := s.den*w.loN
  let margin := numerator - s.num*w.loD
  let bound := fun k => max (s.low-1) (numerator * (2*s.roots.length + 4*k + 4) / margin + 1)
  let k := ((List.range 7).find? (fun t => decide (2 * bound (t+2) ≤ z^(t+2)))).getD 6
  bound (k+2) + 1

/-- A region may stop at a frontier state proved impossible in an earlier region. -/
def traverse (w : Window) (f : Nat → List Nat) (boundary : List SearchState) :
    Nat → SearchState → Bool
  | 0, s => decide (s ∈ boundary) || badPrefix w s.num s.den
  | fuel+1, s =>
    decide (s ∈ boundary) || badPrefix w s.num s.den ||
    (let h := horizon w s
     decide (s.low ≤ h ∧ h ≤ z^(rowCount h)) && tailOK w s.roots s.num s.den h &&
     (possibleValues f s.roots s.low h).all fun y => traverse w f boundary fuel (childState s y))

def Frontier (I : List Nat → Nat → Nat → Nat → Prop) (bs : List SearchState) : Prop :=
  ∀ s ∈ bs, ¬ StateHolds I s

theorem frontier_nil {I} : Frontier I [] := by intro _ h; cases h

theorem frontier_cons {I s bs} (here : ¬ StateHolds I s) (rest : Frontier I bs) :
    Frontier I (s :: bs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact here
  · exact rest _ h

theorem traverse_sound {w I} (m : Model w I) (f : Nat → List Nat) {bs}
    (sealed : Frontier I bs) : ∀ fuel s,
    traverse w f bs fuel s = true → ¬ StateHolds I s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s ok inv
    simp only [traverse, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with hb | hw
    · exact sealed s hb inv
    · exact m.abundantPrefix inv hw
  | succ fuel ih =>
    intro s ok inv
    simp only [traverse, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at ok
    rcases ok with (hb | hw) | ⟨⟨⟨lo,cut⟩,tailOk⟩,childOk⟩
    · exact sealed s hb inv
    · exact m.abundantPrefix inv hw
    rcases m.next inv lo with shift | ⟨y,b,j,d,hp,hz,hl,hh,hd,hpos,hb,shape,hchild⟩
    · exact m.tail shift tailOk
    · have hy := mem_possibleValues f cut hp hz hl hh hd hpos hb shape
      exact ih (childState s y) (childOk y hy) hchild

end W115Phantom
#print axioms W115Phantom.traverse_sound
