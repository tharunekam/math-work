import ThreeFourSix

namespace EricksonFamily.ThreeFourSix

def Realizable (k : Nat) : Prop := ∃ n, Layout n k

def bad : List Nat := [2,5,9,14,27,29,46,90,119]

private def Deficit (room loss : Nat) : Prop :=
  ∃ a b d : Nat, 3*a+4*b+6*d ≤ room ∧ 2*a+3*b+8*d = loss

private structure Atom where
  a : Nat
  b : Nat
  d : Nat
  deriving Inhabited

private def atoms : Array Atom := #[⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨2,1,0⟩,⟨0,0,1⟩,⟨0,3,0⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨2,0,1⟩,⟨1,1,1⟩,⟨0,2,1⟩,⟨2,1,1⟩,⟨0,0,2⟩,⟨0,3,1⟩,⟨1,0,2⟩,⟨0,1,2⟩,⟨2,0,2⟩,⟨1,1,2⟩,⟨0,2,2⟩,⟨2,1,2⟩,⟨0,0,3⟩,⟨0,3,2⟩]

private def cap (s : Nat) := if s < 18 then max 16 (s+1) else s

private theorem base {s : Nat} (bound : s<26) (ne : s≠1) : Deficit (cap s) s := by
  have checked : ∀ i : Fin 26, i.val = 1 ∨
      (3*atoms[i.val]!.a+4*atoms[i.val]!.b+6*atoms[i.val]!.d ≤ cap i.val ∧
       2*atoms[i.val]!.a+3*atoms[i.val]!.b+8*atoms[i.val]!.d = i.val) := by decide +kernel
  rcases checked ⟨s,bound⟩ with eq | h
  · exact (ne eq).elim
  · exact ⟨_,_,_,h⟩

private theorem large_deficit (s : Nat) (lo : 18≤s) : Deficit s s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s<26
    · simpa [cap,show ¬s<18 by omega] using base small (by omega)
    · obtain ⟨a,b,d,room,loss⟩ := ih (s-8) (by omega) (by omega)
      exact ⟨a,b,d+1,by omega,by omega⟩

private theorem near {s n : Nat} (lo : 16≤n) (hi : s<n) (ne : s≠1) : Deficit n s := by
  by_cases small : s<18
  · obtain ⟨a,b,d,room,loss⟩ := base (s:=s) (by omega) ne
    have bound : max 16 (s+1) ≤ n := Nat.max_le.mpr ⟨lo,by omega⟩
    have room' : 3*a+4*b+6*d ≤ max 16 (s+1) := by simpa [cap,small] using room
    exact ⟨a,b,d,Nat.le_trans room' bound,loss⟩
  · obtain ⟨a,b,d,room,loss⟩ := large_deficit s (by omega)
    exact ⟨a,b,d,by omega,loss⟩

private theorem next (k : Nat) : ∃ n r : Nat, 1≤n ∧ r<n ∧ k+r=triangle n := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,r,pos,small,total⟩ := ih
    by_cases zero : r=0
    · exact ⟨n+1,n-1,by omega,by omega,by rw [triangle_succ]; omega⟩
    · exact ⟨n,r-1,pos,by omega,by omega⟩

private theorem triangle_mono {a b : Nat} (ab : a≤b) : triangle a≤triangle b :=
  Nat.div_le_div_right (Nat.mul_le_mul ab (Nat.sub_le_sub_right ab 1))

/-- Every full internal palette of size at least 120 has a block layout. -/
theorem from_120 {k : Nat} (hi : 120≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,pos,rsmall,total⟩ := next k
  have lo : 16≤n := by
    apply Classical.byContradiction
    intro small
    have h := triangle_mono (a:=n) (b:=15) (by omega)
    change triangle n ≤ 105 at h
    omega
  by_cases one : r=1
  · have enough : 18≤n+1 := by
      apply Classical.byContradiction
      intro small
      have h := triangle_mono (a:=n) (b:=16) (by omega)
      change triangle n≤120 at h
      omega
    obtain ⟨a,b,d,room,loss⟩ := large_deficit (n+1) enough
    exact ⟨n+1,a,b,d,room,by rw [triangle_succ]; omega⟩
  · obtain ⟨a,b,d,room,loss⟩ := near lo rsmall one
    exact ⟨n,a,b,d,room,by omega⟩

private structure LowerWitness where
  n : Nat
  a : Nat
  b : Nat
  d : Nat
  deriving Inhabited

private def layouts : Array LowerWitness := #[
  ⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨0,0,0,0⟩,⟨3,0,0,0⟩,⟨4,1,0,0⟩,⟨0,0,0,0⟩,⟨4,0,0,0⟩,⟨5,0,1,0⟩,
  ⟨5,1,0,0⟩,⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨6,2,0,0⟩,⟨6,0,1,0⟩,⟨6,1,0,0⟩,⟨0,0,0,0⟩,⟨6,0,0,0⟩,
  ⟨7,1,1,0⟩,⟨7,2,0,0⟩,⟨7,0,1,0⟩,⟨7,1,0,0⟩,⟨8,0,0,1⟩,⟨7,0,0,0⟩,⟨8,0,2,0⟩,⟨8,1,1,0⟩,
  ⟨8,2,0,0⟩,⟨8,0,1,0⟩,⟨8,1,0,0⟩,⟨0,0,0,0⟩,⟨8,0,0,0⟩,⟨0,0,0,0⟩,⟨9,0,2,0⟩,⟨9,1,1,0⟩,
  ⟨9,2,0,0⟩,⟨9,0,1,0⟩,⟨9,1,0,0⟩,⟨10,1,0,1⟩,⟨9,0,0,0⟩,⟨10,0,0,1⟩,⟨10,2,1,0⟩,⟨10,0,2,0⟩,
  ⟨10,1,1,0⟩,⟨10,2,0,0⟩,⟨10,0,1,0⟩,⟨10,1,0,0⟩,⟨11,0,1,1⟩,⟨10,0,0,0⟩,⟨0,0,0,0⟩,⟨11,0,0,1⟩,
  ⟨11,2,1,0⟩,⟨11,0,2,0⟩,⟨11,1,1,0⟩,⟨11,2,0,0⟩,⟨11,0,1,0⟩,⟨11,1,0,0⟩,⟨12,2,0,1⟩,⟨11,0,0,0⟩,
  ⟨12,1,0,1⟩,⟨12,0,3,0⟩,⟨12,0,0,1⟩,⟨12,2,1,0⟩,⟨12,0,2,0⟩,⟨12,1,1,0⟩,⟨12,2,0,0⟩,⟨12,0,1,0⟩,
  ⟨12,1,0,0⟩,⟨13,1,1,1⟩,⟨12,0,0,0⟩,⟨13,0,1,1⟩,⟨13,1,0,1⟩,⟨13,0,3,0⟩,⟨13,0,0,1⟩,⟨13,2,1,0⟩,
  ⟨13,0,2,0⟩,⟨13,1,1,0⟩,⟨13,2,0,0⟩,⟨13,0,1,0⟩,⟨13,1,0,0⟩,⟨14,0,2,1⟩,⟨13,0,0,0⟩,⟨14,2,0,1⟩,
  ⟨14,0,1,1⟩,⟨14,1,0,1⟩,⟨14,0,3,0⟩,⟨14,0,0,1⟩,⟨14,2,1,0⟩,⟨14,0,2,0⟩,⟨14,1,1,0⟩,⟨14,2,0,0⟩,
  ⟨14,0,1,0⟩,⟨14,1,0,0⟩,⟨0,0,0,0⟩,⟨14,0,0,0⟩,⟨15,1,1,1⟩,⟨15,2,0,1⟩,⟨15,0,1,1⟩,⟨15,1,0,1⟩,
  ⟨15,0,3,0⟩,⟨15,0,0,1⟩,⟨15,2,1,0⟩,⟨15,0,2,0⟩,⟨15,1,1,0⟩,⟨15,2,0,0⟩,⟨15,0,1,0⟩,⟨15,1,0,0⟩,
  ⟨16,0,0,2⟩,⟨15,0,0,0⟩,⟨16,0,2,1⟩,⟨16,1,1,1⟩,⟨16,0,4,0⟩,⟨16,0,1,1⟩,⟨16,1,0,1⟩,⟨16,0,3,0⟩,
  ⟨16,0,0,1⟩,⟨16,2,1,0⟩,⟨16,0,2,0⟩,⟨16,1,1,0⟩,⟨16,2,0,0⟩,⟨16,0,1,0⟩,⟨16,1,0,0⟩,⟨0,0,0,0⟩
]

private def LowerWitness.valid (p : LowerWitness) (k : Nat) : Bool :=
  decide (3*p.a+4*p.b+6*p.d ≤ p.n ∧ k+2*p.a+3*p.b+8*p.d=triangle p.n)

private theorem finite {k : Nat} (small : k < 120) (allowed : k∉bad) : Realizable k := by
  have checked : ∀ i : Fin 120, i.val∈bad ∨ (layouts[i.val]!).valid i.val = true := by decide +kernel
  rcases checked ⟨k,small⟩ with ex | h
  · exact (allowed ex).elim
  · let w := layouts[k]!
    change w.valid k = true at h
    exact ⟨w.n,w.a,w.b,w.d,of_decide_eq_true h⟩

theorem not_bad {k : Nat} (ok : Realizable k) : k∉bad := by
  intro ex
  obtain ⟨n,a,b,d,room,total⟩ := ok
  have limits : (bad.all fun x => decide (x≤119)) = true := by decide +kernel
  have maxk := of_decide_eq_true (List.all_eq_true.mp limits k ex)
  have bound : n < 18 := by
    apply Classical.byContradiction
    intro hn
    have mul := Nat.mul_le_mul_left n (show 17≤n-1 by omega)
    rw [Nat.mul_comm n 17] at mul
    have budget : 3*(2*a+3*b+8*d) ≤ 4*n := by omega
    unfold triangle at total
    omega
  have check : ∀ i : Fin 18, ∀ u : Fin 6, ∀ v : Fin 5, ∀ w : Fin 3,
      3*u.val+4*v.val+6*w.val≤i.val →
      triangle i.val-(2*u.val+3*v.val+8*w.val) ∉ bad := by decide +kernel
  have hk := check ⟨n,bound⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩ room
  change triangle n-(2*a+3*b+8*d) ∉ bad at hk
  have eq : triangle n-(2*a+3*b+8*d) = k := by omega
  exact hk (eq.symm ▸ ex)

theorem classification (k : Nat) : Realizable k ↔ k∉bad := by
  constructor
  · exact not_bad
  · intro allowed
    by_cases high : 120≤k
    · exact from_120 high
    · exact finite (by omega) allowed

theorem missing14 : ¬Realizable 14 := fun h => not_bad h (by decide +kernel)

theorem sharp119 : ¬Realizable 119 := fun h => not_bad h (by decide +kernel)

#print axioms classification
#print axioms sharp119
end EricksonFamily.ThreeFourSix
