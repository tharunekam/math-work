module
public import Init
@[expose] public section
namespace Erdos552.ExteriorSpectrum

private structure Ranks where
  const : Nat
  alt : Nat
  zero : Nat

private def ranks : Nat → Nat → Ranks
  | 14, 53 => ⟨18, 18, 7⟩
  | 14, 54 => ⟨18, 18, 7⟩
  | 14, 55 => ⟨18, 19, 7⟩
  | 14, 56 => ⟨18, 19, 7⟩
  | 14, 57 => ⟨18, 19, 8⟩
  | 14, 58 => ⟨19, 20, 8⟩
  | 14, 59 => ⟨19, 20, 8⟩
  | 14, 60 => ⟨19, 20, 8⟩
  | 14, 61 => ⟨19, 21, 8⟩
  | 16, 69 => ⟨13, 22, 8⟩
  | 16, 70 => ⟨13, 22, 8⟩
  | 16, 71 => ⟨13, 23, 8⟩
  | 16, 72 => ⟨13, 23, 8⟩
  | 16, 73 => ⟨13, 23, 10⟩
  | 16, 74 => ⟨13, 24, 10⟩
  | 16, 75 => ⟨13, 24, 10⟩
  | 16, 76 => ⟨13, 24, 10⟩
  | 16, 77 => ⟨13, 24, 10⟩
  | _, _ => ⟨0, 0, 0⟩

private def qAt (i : Fin 2) := 14+2*i.val
private def pAt (i : Fin 2) (j : Fin 9) := 53+16*i.val+j.val
abbrev H (q : Nat) := q*q+q+1
abbrev Lambda (q p : Nat) := 4*p-H q

abbrev ConstBound (q p r : Nat) : Prop :=
  H q ≤ r*q+p ∧ (q=16 ∨ (p-q-1)^2 ≤ r*(r*q+p-H q))
abbrev AltBound (q p r : Nat) : Prop :=
  3*p ≤ r*(q+4) ∧ p^2 ≤ r*(r*(q+4)-3*p)
abbrev ZeroBound (q p r : Nat) : Prop :=
  2*p ≤ r*(q+2) ∧ (q=14 ∨ r%2=0)

private def lowerNum (q p s a b c : Nat) :=
  let l := Lambda q p
  max ((q+1)*(s-2*q-2)*l)
    ((q*a+(q+4)*b+(q+2)*c+(q+1)^2)*l + 4*p*s - ((H q+4*p)*l + 16*p*(q+1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ranks_checked : ∀ (i : Fin 2) (j : Fin 9),
    let q := qAt i
    let p := pAt i j
    let v := ranks q p
    (v.const < 32 ∧ v.alt < 32 ∧ v.zero < 32) ∧
    ∀ r : Fin 32,
      (ConstBound q p r.val → v.const ≤ r.val) ∧
      (AltBound q p r.val → v.alt ≤ r.val) ∧
      (ZeroBound q p r.val → v.zero ≤ r.val) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exterior_checked : ∀ (i : Fin 2) (j : Fin 9) (z : Fin 106),
    let q := qAt i
    let p := pAt i j
    let s := z.val
    let l := Lambda q p
    let v := ranks q p
    let n := lowerNum q p s v.const v.alt v.zero
    2*q+2 ≤ s → s ≤ 6*q+9 → 16*p ≤ l*s → (q+1)*l ≤ 8*p →
      s*(s*(s-1)-8*p)*l^2 < n*(n-s*l) := by decide

/-- The exterior adjacency trace, together with the core rank bounds, excludes
quotient degree fourteen and sixteen in a two-exterior family of leave squares.
The argument uses only natural-number inequalities derived from the graph. -/
theorem exclude_fourteen_sixteen (q p s m a b c : Nat) (hq : q=14 ∨ q=16)
    (columns : 16*p ≤ Lambda q p*s) (positive : H q < 4*p)
    (nonnegDiag : (q+1)*Lambda q p ≤ 8*p)
    (outsideBounds : 2*q+2 ≤ s ∧ s ≤ 6*q+9)
    (const : ConstBound q p a) (alt : AltBound q p b) (zero : ZeroBound q p c)
    (extMin : (q+1)*(s-2*q-2) ≤ m)
    (energy : (q*a+(q+4)*b+(q+2)*c+(q+1)^2)*Lambda q p+4*p*s
      ≤ m*Lambda q p+((H q+4*p)*Lambda q p+16*p*(q+1)))
    (wedges : m*(m-s) ≤ s*(s*(s-1)-8*p)) : False := by
  let i : Fin 2 := ⟨(q-14)/2,by rcases hq with rfl|rfl <;> decide⟩
  have qi : qAt i = q := by rcases hq with rfl|rfl <;> rfl
  have pr : 53+16*i.val ≤ p ∧ p < 53+16*i.val+9 := by
    rcases hq with rfl|rfl
    · change 211 < 4*p at positive
      change 15*(4*p-211) ≤ 8*p at nonnegDiag
      change 53 ≤ p ∧ p < 62
      omega
    · change 273 < 4*p at positive
      change 17*(4*p-273) ≤ 8*p at nonnegDiag
      change 69 ≤ p ∧ p < 78
      omega
  let j : Fin 9 := ⟨p-(53+16*i.val),by omega⟩
  have pj : pAt i j=p := by change 53+16*i.val+(p-(53+16*i.val))=p; omega
  let v := ranks q p
  have bounds := ranks_checked i j
  dsimp only at bounds
  rw [qi,pj] at bounds
  have ca : v.const ≤ a := by
    by_cases h : a<32
    · exact ((bounds.2 ⟨a,h⟩).1 const)
    · have := bounds.1.1; change (ranks q p).const ≤ a; omega
  have ab : v.alt ≤ b := by
    by_cases h : b<32
    · exact ((bounds.2 ⟨b,h⟩).2.1 alt)
    · have := bounds.1.2.1; change (ranks q p).alt ≤ b; omega
  have ze : v.zero ≤ c := by
    by_cases h : c<32
    · exact ((bounds.2 ⟨c,h⟩).2.2 zero)
    · have := bounds.1.2.2; change (ranks q p).zero ≤ c; omega
  have sz : s<106 := by rcases hq with rfl|rfl <;> omega
  have test := exterior_checked i j ⟨s,sz⟩
  dsimp only at test
  rw [qi,pj] at test
  have impossible := test outsideBounds.1 outsideBounds.2 columns nonnegDiag
  let l := Lambda q p
  let n := lowerNum q p s v.const v.alt v.zero
  have rankLe := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left q ca) (Nat.mul_le_mul_left (q+4) ab)) (Nat.mul_le_mul_left (q+2) ze)) ((q+1)^2)
  have raw := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right l rankLe) (4*p*s)) energy
  have upper : n ≤ m*l := by
    apply Nat.max_le.mpr
    exact ⟨Nat.mul_le_mul_right l extMin, Nat.sub_le_of_le_add raw⟩
  have prod := Nat.mul_le_mul upper (Nat.sub_le_sub_right upper (s*l))
  have factor : (m*l)*(m*l-s*l) = (m*(m-s))*l^2 := by
    rw [← Nat.sub_mul]; grind only
  rw [factor] at prod
  have last := Nat.le_trans prod (Nat.mul_le_mul_right (l^2) wedges)
  exact Nat.not_lt_of_ge last impossible

end Erdos552.ExteriorSpectrum
#print axioms Erdos552.ExteriorSpectrum.exclude_fourteen_sixteen
