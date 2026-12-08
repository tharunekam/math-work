import Init

/-! Arithmetic passage from many offsets at a fixed input to distinct Sun witnesses. -/
namespace SunProgressionWitnesses

def WithRoots (n u v : Nat) : Prop :=
  ∃ a b c d x y : Nat, u=2^a*3^b ∧ v=2^c*5^d ∧ n=u^2+v^2+x^2+y^2

def Norm (s : Nat) : Prop := ∃ x y : Nat, s=x^2+y^2

private theorem pow_sq (V t j : Nat) : ((V^t)^2)^j = (V^(t*j))^2 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1
  ac_rfl

/-- Distinct exponent indices for s+G^j=m give distinct allowed second
coordinates in representations of m+u². The admissible first coordinate is fixed. -/
theorem many {m u V t : Nat} (first : ∃ a b : Nat, u=2^a*3^b)
    (base : V=2 ∨ V=5) (stride : 0<t) (js : List Nat) (distinct : js.Nodup)
    (reps : ∀ j ∈ js, ∃ s, Norm s ∧ m=s+((V^t)^2)^j) :
    ∃ roots : List Nat, roots.Nodup ∧ roots.length=js.length ∧
      ∀ v ∈ roots, WithRoots (m+u^2) u v := by
  let F (j : Nat) := V^(t*j)
  have vbig : 1<V := by rcases base with h | h <;> omega
  have inj {i j : Nat} (h : F i=F j) : i=j := by
    change V^(t*i)=V^(t*j) at h
    apply Nat.mul_left_cancel stride
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right vbig).mp (Nat.le_of_eq h))
      ((Nat.pow_le_pow_iff_right vbig).mp (Nat.le_of_eq h.symm))
  refine ⟨js.map F, List.pairwise_map.mpr (distinct.imp (fun ne eqn => ne (inj eqn))), List.length_map _, ?_⟩
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  obtain ⟨s,⟨x,y,hs⟩,hm⟩ := reps j hj
  obtain ⟨a,b,hu⟩ := first
  have total : m+u^2=u^2+(F j)^2+x^2+y^2 := by rw [hm,hs,pow_sq]; dsimp [F]; omega
  rcases base with h | h
  · exact ⟨a,b,t*j,0,x,y,hu,by simp [F,h],total⟩
  · exact ⟨a,b,0,t*j,x,y,hu,by simp [F,h],total⟩

/-- A power that is idempotent modulo Q stays in that class at every
positive exponent. -/
theorem stable_power {G Q : Nat} (idem : (G*G)%Q=G%Q) (j : Nat) :
    G^(j+1)%Q=G%Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod, idem]

theorem residue {u G Q m s j d : Nat} (idem : (G*G)%Q=G%Q)
    (source : s%Q=d%Q) (input : m=s+G^(j+1)) :
    (m+u^2)%Q=(d+G+u^2)%Q := by
  have inner : m%Q=(d+G)%Q := by
    rw [input, Nat.add_mod s, source, stable_power idem, ← Nat.add_mod]
  rw [Nat.add_mod m, inner, ← Nat.add_mod]

/-- The two possible squares for the fixed first coordinate differ by a
power of two. An odd factor greater than one cannot divide both differences. -/
theorem available_odd_class {p h B : Nat} (positive : 1<p) (odd : p%2=1)
    (evenFirst : Bool) :
    let a := if evenFirst then 2 else 1
    let b := 3*a
    (a^2+B)%p≠h%p ∨ (b^2+B)%p≠h%p := by
  have cancel {d n : Nat} (hx : (n+d)%p=n%p) : p ∣ d := by
    refine ⟨(n+d)/p - n/p, ?_⟩
    rw [Nat.mul_sub]
    have h1 := Nat.mod_add_div (n+d) p
    have h2 := Nat.mod_add_div n p
    omega
  have no8 : ¬ p ∣ 8 := by
    intro dvd
    have le := Nat.le_of_dvd (by decide : 0<8) dvd
    have table : ∀ x : Fin 9, 1<x.val → x.val%2=1 → ¬x.val ∣ 8 := by decide +kernel
    exact table ⟨p, by omega⟩ positive odd dvd
  have no32 : ¬ p ∣ 32 := by
    intro dvd
    have le := Nat.le_of_dvd (by decide : 0<32) dvd
    have table : ∀ x : Fin 33, 1<x.val → x.val%2=1 → ¬x.val ∣ 32 := by decide +kernel
    exact table ⟨p, by omega⟩ positive odd dvd
  cases evenFirst
  · change (1+B)%p ≠ h%p ∨ (9+B)%p ≠ h%p
    by_cases ha : (1+B)%p=h%p
    · right
      intro hb
      apply no8 (cancel (n:=1+B) _)
      rw [show 1+B+8=9+B by omega,hb,ha]
    · exact Or.inl ha
  · change (4+B)%p ≠ h%p ∨ (36+B)%p ≠ h%p
    by_cases ha : (4+B)%p=h%p
    · right
      intro hb
      apply no32 (cancel (n:=4+B) _)
      rw [show 4+B+32=36+B by omega,hb,ha]
    · exact Or.inl ha

end SunProgressionWitnesses
