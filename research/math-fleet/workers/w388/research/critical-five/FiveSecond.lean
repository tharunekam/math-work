prelude
import Init.Omega
import Init.Data.Nat.Dvd
import Init.RCases
import Init.ByCases
import Init.Classical

/-! Simultaneous assignment in the four-prime mod-five construction. -/
namespace WheelFiveSecond

/-- All positive cofactors below nineteen with no retained small prime factor. -/
theorem private_cofactor (m : Nat) (hm : 0 < m) (bound : m < 19)
    (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) (h5 : ¬5 ∣ m) (h7 : ¬7 ∣ m)
    (h13 : ¬13 ∣ m) (h17 : ¬17 ∣ m) : m = 1 ∨ m = 11 := by
  have cases : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 := by omega
  rcases cases with v|v|v|v|v|v|v|v|v|v|v|v|v|v|v|v|v|v <;> subst m <;>
    first | decide | exact False.elim (h2 (by decide)) | exact False.elim (h3 (by decide))
          | exact False.elim (h5 (by decide)) | exact False.elim (h7 (by decide))
          | exact False.elim (h13 (by decide)) | exact False.elim (h17 (by decide))

structure Move where
  p : Nat
  a : Nat
  b : Nat
  c : Nat
  payerOne : Nat
  payerEleven : Nat
  negA : Nat
  negB : Nat
  posC : Nat
  hole : Nat

def Owns (t : Move) (s : Nat) : Prop :=
  s=t.p ∨ s=t.a ∨ s=t.b ∨ s=t.c

/-- Rows p,a,b,c are disjoint within one move. The three location equations
encode -a,-b,+c for the same signed progression 5(j-N)+2. -/
def Valid (N : Nat) (t : Move) : Prop :=
  t.p≠t.a ∧ t.p≠t.b ∧ t.p≠t.c ∧ t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c ∧
  t.b+10*t.p=t.a ∧ t.c+t.a=30*t.p ∧
  5*t.negA+2+t.a=5*N ∧ 5*t.negB+2+t.b=5*N ∧ 5*t.posC+2=5*N+t.c

def destination (t : Move) (s : Nat) : Nat :=
  if s=t.p then t.negA else if s=t.a then t.payerOne
  else if s=t.b then t.payerEleven else t.hole

theorem reassign_matching (N : Nat) (active : Move → Prop) (old : Nat → Nat)
    (valid : ∀ t, active t → Valid N t)
    (disjoint : ∀ t u s, active t → active u → Owns t s → Owns u s → t = u) :
    ∃ row : Nat → Nat,
      (∀ t, active t →
        t.negA%t.p = row t.p%t.p ∧ t.negB%t.p = row t.p%t.p ∧
        t.posC%t.p = row t.p%t.p ∧ t.payerOne%t.a = row t.a%t.a ∧
        t.payerEleven%t.b = row t.b%t.b ∧ t.hole%t.c = row t.c%t.c) ∧
      (∀ s, (∀ t, active t → ¬ Owns t s) → row s = old s) := by
  classical
  let row (s : Nat) := if h : ∃ t, active t ∧ Owns t s then
      destination (Classical.choose h) s else old s
  refine ⟨row,?_,?_⟩
  · have atMove (t : Move) (live : active t) (s : Nat) (owns : Owns t s) :
        row s = destination t s := by
      have witness : ∃ u, active u ∧ Owns u s := ⟨t,live,owns⟩
      have facts := Classical.choose_spec witness
      have eq := disjoint (Classical.choose witness) t s facts.1 live facts.2 owns
      simp only [row,dif_pos witness,eq]
    intro t ht
    obtain ⟨pa,pb,pc,ab,ac,bc,bdef,cdef,aloc,bloc,cloc⟩ := valid t ht
    have rp := atMove t ht t.p (Or.inl rfl)
    have ra := atMove t ht t.a (Or.inr (Or.inl rfl))
    have rb := atMove t ht t.b (Or.inr (Or.inr (Or.inl rfl)))
    have rc := atMove t ht t.c (Or.inr (Or.inr (Or.inr rfl)))
    have gapB : t.negB = t.negA+2*t.p := by omega
    have gapC : t.posC = t.negA+6*t.p := by omega
    have jointB : t.negB%t.p = t.negA%t.p := by
      rw [gapB,Nat.mul_comm 2 t.p,Nat.add_mul_mod_self_left]
    have jointC : t.posC%t.p = t.negA%t.p := by
      rw [gapC,Nat.mul_comm 6 t.p,Nat.add_mul_mod_self_left]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [rp,destination]
    · simpa [rp,destination] using jointB
    · simpa [rp,destination] using jointC
    · simp [ra,destination,Ne.symm pa]
    · simp [rb,destination,Ne.symm pb,Ne.symm ab]
    · simp [rc,destination,Ne.symm pc,Ne.symm ac,Ne.symm bc]
  · intro s out
    have empty : ¬ ∃ t, active t ∧ Owns t s := by
      rintro ⟨t,ht,owns⟩
      exact out t ht owns
    simp only [row,dif_neg empty]

#print axioms private_cofactor
#print axioms reassign_matching
end WheelFiveSecond
