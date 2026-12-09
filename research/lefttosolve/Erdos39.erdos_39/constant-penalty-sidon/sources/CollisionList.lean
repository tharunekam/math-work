prelude
import CollisionWitness


namespace DenseSidon.MixedRadix

/-- Nonzero signed coefficients of absolute value at most n. -/
def signedCoefficients : Nat → List Int
  | 0 => []
  | n+1 => Int.ofNat (n+1) :: Int.negSucc n :: signedCoefficients n

theorem signedCoefficients_length (n : Nat) : (signedCoefficients n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [signedCoefficients,List.length_cons,ih]; omega

theorem signedCoefficients_mem {z : Int} {n : Nat} (nz : z≠0) (le : z.natAbs≤n) :
    z ∈ signedCoefficients n := by
  induction n with
  | zero => cases z <;> simp_all
  | succ n ih =>
    simp only [signedCoefficients,List.mem_cons]
    by_cases small : z.natAbs ≤ n
    · exact Or.inr (Or.inr (ih small))
    · cases z with
      | ofNat k => exact Or.inl (by congr 1; change k≤n+1 at le; change ¬k≤n at small; omega)
      | negSucc k => exact Or.inr (Or.inl (by congr 1; change k+1≤n+1 at le; change ¬k+1≤n at small; omega))

/-- All collision witnesses for a fixed large and small height, with multiplicity. -/
noncomputable def collisionList (q r U V : Nat) (small : List Nat) : List Int :=
  (signedCoefficients U).flatMap fun u => (signedCoefficients V).flatMap fun v =>
    small.map fun (d : Nat) => (q:Int)*u + (r:Int)*v*d

private theorem uniform_length {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (len : ∀ x, (f x).length=n) : (l.flatMap f).length=l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.succ_mul]
    omega

theorem collisionList_length (q r U V : Nat) (small : List Nat) :
    (collisionList q r U V small).length = (2*U)*((2*V)*small.length) := by
  unfold collisionList
  rw [uniform_length _ _ ((2*V)*small.length) (fun u => by
    rw [uniform_length _ _ small.length (fun v => List.length_map _),signedCoefficients_length]),
    signedCoefficients_length]

theorem collisionList_covers (lo hi : List Nat) (cl : coprimeChain lo) (ch : coprimeChain hi)
    {a b c d W Z : Nat} (ap : 0<a) (bd : b≠d) (ac : a≠c) (products : a*b≠c*d)
    (lmod : ∀ q, q∈lo → (a*b)%q=(c*d)%q) (hmod : ∀ q, q∈hi → c%q=a%q)
    (lp : 0<lo.prod) (hp : 0<hi.prod) (lcap : max (a*b) (c*d) ≤ W)
    (hcap : max c a ≤ Z) (small : List Nat) (mem : d∈small) :
    ∃ s ∈ collisionList lo.prod hi.prod (W/lo.prod) (Z/hi.prod) small,
      s≠0 ∧ (a:Int) ∣ s := by
  obtain ⟨u,v,un,vn,ub,vb,nonzero,factor⟩ := collision_divisor lo hi cl ch ap bd ac products lmod hmod
  have hu : u.natAbs ≤ W/lo.prod := (Nat.le_div_iff_mul_le lp).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans ub lcap)
  have hv : v.natAbs ≤ Z/hi.prod := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans vb hcap)
  exact ⟨_,List.mem_flatMap.mpr ⟨u,signedCoefficients_mem un hu,List.mem_flatMap.mpr
    ⟨v,signedCoefficients_mem vn hv,List.mem_map.mpr ⟨d,mem,rfl⟩⟩⟩,nonzero,factor⟩

/-- A nonzero witness below B² cannot discard two different, coprime labels
at least B. -/
theorem unique_large_divisor {B p q : Nat} {s : Int} (ne : s≠0) (lowp : B≤p) (lowq : B≤q)
    (sz : s.natAbs < B*B) (cp : Nat.Coprime p q) (divp : (p:Int) ∣ s) (divq : (q:Int) ∣ s) : False := by
  have natDvd {r : Nat} (hr : (r:Int) ∣ s) : r ∣ s.natAbs := by
    obtain ⟨x,hx⟩ := hr
    exact ⟨x.natAbs, by simp [hx,Int.natAbs_mul]⟩
  have both := cp.mul_dvd_of_dvd_of_dvd (natDvd divp) (natDvd divq)
  have pos : 0<s.natAbs := by cases s <;> simp_all <;> omega
  have upper := Nat.le_of_dvd pos both
  have lower := Nat.mul_le_mul lowp lowq
  omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.collisionList_covers
#print axioms DenseSidon.MixedRadix.collisionList_length
#print axioms DenseSidon.MixedRadix.unique_large_divisor
