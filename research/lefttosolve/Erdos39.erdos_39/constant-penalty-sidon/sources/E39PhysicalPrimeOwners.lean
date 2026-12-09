import E39PrunedPrimeOwners
import SurvivingWords

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- All original physical requirements, evaluated on the two explicitly
reconstructed integers. Truncation to naturals is used only after checking sign. -/
structure Physical (F : Coordinates) (P : ℕ → Prop) (k s a d : ℕ) (b c : ℤ) : Prop where
  nonnegative_left : 0≤b
  nonnegative_right : 0≤c
  large_left : P a
  small_left : P b.toNat
  large_right : P c.toNat
  small_right : P d
  height_a : F.height a=k
  height_c : F.height c.toNat=k
  height_b : F.height b.toNat=s
  height_d : F.height d=s
  ordered : s≤k
  same_words : F.word a+F.word b.toNat=F.word c.toNat+F.word d
  different :
    ¬((F.word a=F.word c.toNat ∧ F.word b.toNat=F.word d) ∨
      (F.word a=F.word d ∧ F.word b.toNat=F.word c.toNat))

noncomputable def testedRow (F : Coordinates) (large : ℕ → Finset ℕ) (small : ℕ → List ℕ)
    (cap : ℕ → ℕ) (k s : ℕ) (test : ℕ → ℕ → ℤ → ℤ → Prop) : Finset ℕ :=
  let q:=2*(moduli F.q 0 s).prod
  let r:=2*(moduli F.q s (k-s)).prod
  owners (large k) (small s) q r (cap k*cap s/q) (cap k/r) test

noncomputable def physicalRow (F : Coordinates) (P : ℕ → Prop)
    (large : ℕ → Finset ℕ) (small : ℕ → List ℕ) (cap : ℕ → ℕ) (k s : ℕ) : Finset ℕ :=
  testedRow F large small cap k s (Physical F P k s)

/-- Membership in a pruned row yields a nontrivial collision in the original
word family, with its actual owner and smaller height. -/
theorem physicalRow_sound {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} {a k s : ℕ}
    (mem : a∈physicalRow F P large small cap k s) :
    P a ∧ F.height a=k ∧ s≤k ∧ F.discard P a := by
  classical
  obtain ⟨_,u,hu,v,hv,d,hd,nz,div,z,hz,pass⟩ := Finset.mem_filter.mp mem
  refine ⟨pass.large_left,pass.height_a,pass.ordered,z.1.toNat,z.2.toNat,d,
    pass.small_left,pass.large_right,pass.small_right,?_,?_,pass.same_words,pass.different⟩
  · rw [pass.height_b,pass.height_a]
    exact pass.ordered
  · rw [pass.height_d,pass.height_c]
    exact pass.ordered

private theorem block_props (q : ℕ → ℕ) (pos : ∀ i, 0<q i) (odd : ∀ i, Nat.Coprime 2 (q i))
    (s n : ℕ) : 0<(moduli q s n).prod ∧ Nat.Coprime 2 (moduli q s n).prod := by
  induction n with
  | zero => decide
  | succ n ih => exact ⟨Nat.mul_pos (pos (s+n)) ih.1,(odd (s+n)).mul_right ih.2⟩

/-- Hypotheses shared by all admissible prime-height schedules. -/
structure OwnerGeometry (F : Coordinates) (P : ℕ → Prop)
    (large : ℕ → Finset ℕ) (small : ℕ → List ℕ) (cap : ℕ → ℕ) : Prop where
  mod_pos : ∀ i, 0<F.q i
  mod_odd : ∀ i, Nat.Coprime 2 (F.q i)
  mod_independent : ∀ i j, j<i → Nat.Coprime (F.q i) (F.q j)
  valid : ∀ p, P p → F.valid p
  positive : ∀ p, P p → p≠0
  odd : ∀ p, P p → p%2=1
  bounded : ∀ p, P p → p≤cap (F.height p)
  all_large : ∀ p, P p → p∈large (F.height p)
  all_small : ∀ p, P p → p∈small (F.height p)
  unique_products : ∀ a b c d, P a → P b → P c → P d → a*b=c*d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- A fixed nontrivial word collision occupies its concrete row for every
predicate passed by its reconstructed natural labels. -/
theorem testedRow_of_collision {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap)
    {a b c d : ℕ} (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (ba : F.height b≤F.height a) (dc : F.height d≤F.height c)
    (eq : F.word a+F.word b=F.word c+F.word d)
    (nt : ¬((F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c)))
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (pass : test a d b c) :
    a∈testedRow F large small cap (F.height a) (F.height b) test := by
  obtain ⟨sh,lg,low,high⟩ := F.collision_coordinates G.mod_pos (G.valid a pa)
    (G.valid b pb) (G.valid c pc) (G.valid d pd) ba dc eq
  let k:=F.height a
  let s:=F.height b
  let lo:=moduli F.q 0 s
  let hi:=moduli F.q s (k-s)
  have ac : a≠c := by intro bad;subst c;exact nt (Or.inl ⟨rfl,by omega⟩)
  have bd : b≠d := by intro bad;subst d;exact nt (Or.inl ⟨by omega,rfl⟩)
  have pr : a*b≠c*d := by
    intro equal
    rcases G.unique_products a b c d pa pb pc pd equal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nt (Or.inl ⟨rfl,rfl⟩)
    · exact nt (Or.inr ⟨rfl,rfl⟩)
  have ua := G.bounded a pa
  have ub := G.bounded b pb
  have uc := G.bounded c pc
  have ud := G.bounded d pd
  rw [←lg] at uc
  rw [←sh] at ud
  have lcap : max (a*b) (c*d)≤cap k*cap s :=
    Nat.max_le.mpr ⟨Nat.mul_le_mul ua ub,Nat.mul_le_mul uc ud⟩
  have hcap : max c a≤cap k := Nat.max_le.mpr ⟨uc,ua⟩
  have lower := block_props F.q G.mod_pos G.mod_odd 0 s
  have upper := block_props F.q G.mod_pos G.mod_odd s (k-s)
  have pl : (a*b)%2=(c*d)%2 := by
    simp only [Nat.mul_mod a b 2,Nat.mul_mod c d 2,G.odd a pa,G.odd b pb,G.odd c pc,G.odd d pd]
  have ph : c%2=a%2 := (G.odd c pc).trans (G.odd a pa).symm
  have smallD : d∈small s := by change d∈small (F.height b);rw [sh];exact G.all_small d pd
  exact owners_complete lo hi (coprime_moduli _ G.mod_independent _ _)
    (coprime_moduli _ G.mod_independent _ _) lower.2 upper.2 (G.all_large a pa)
    smallD (G.positive a pa) bd ac pr low high pl ph lower.1 upper.1 lcap hcap pass

theorem physical_of_collision {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap)
    {a b c d : ℕ} (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (ba : F.height b≤F.height a) (dc : F.height d≤F.height c)
    (eq : F.word a+F.word b=F.word c+F.word d)
    (nt : ¬((F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c))) :
    Physical F P (F.height a) (F.height b) a d b c := by
  obtain ⟨sh,lg,_,_⟩ := F.collision_coordinates G.mod_pos (G.valid a pa)
    (G.valid b pb) (G.valid c pc) (G.valid d pd) ba dc eq
  let k:=F.height a
  let s:=F.height b
  exact
    { nonnegative_left := by positivity
      nonnegative_right := by positivity
      large_left := pa
      small_left := by simpa using pb
      large_right := by simpa using pc
      small_right := pd
      height_a := rfl
      height_c := by simpa [k] using lg.symm
      height_b := by simp [s]
      height_d := sh.symm
      ordered := ba
      same_words := by simpa using eq
      different := by simpa using nt }

/-- The union of the true rows at a height contains every actual deletion.
Together with soundness, this turns the counting problem into one about the
number of distinct primes in checked two-completion records. -/
theorem physicalRow_complete {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap)
    {a : ℕ} (pa : P a) (h : F.discard P a) :
    ∃ s≤F.height a, a∈physicalRow F P large small cap (F.height a) s := by
  obtain ⟨b,c,d,pb,pc,pd,ba,dc,eq,nt⟩ := h
  exact ⟨F.height b,ba,testedRow_of_collision G pa pb pc pd ba dc eq nt
    (physical_of_collision G pa pb pc pd ba dc eq nt)⟩

/-- Take a finite union across both heights so an owner is counted exactly once,
even if it has multiple witnesses, orientations or smaller heights. -/
noncomputable def discardedThrough (F : Coordinates) (P : ℕ → Prop)
    (large : ℕ → Finset ℕ) (small : ℕ → List ℕ) (cap : ℕ → ℕ) (K : ℕ) : Finset ℕ :=
  (Finset.range (K+1)).biUnion fun k => (Finset.range (k+1)).biUnion fun s =>
    physicalRow F P large small cap k s

theorem discardedThrough_iff {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap)
    (a K : ℕ) : a∈discardedThrough F P large small cap K ↔
      P a ∧ F.height a≤K ∧ F.discard P a := by
  classical
  constructor
  · intro mem
    obtain ⟨k,hk,inside⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨s,_,row⟩ := Finset.mem_biUnion.mp inside
    obtain ⟨pa,level,_,bad⟩ := physicalRow_sound row
    refine ⟨pa,?_,bad⟩
    rw [level]
    have bound := Finset.mem_range.mp hk
    omega
  · rintro ⟨pa,level,bad⟩
    obtain ⟨s,sk,row⟩ := physicalRow_complete G pa bad
    exact Finset.mem_biUnion.mpr ⟨F.height a,Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨s,Finset.mem_range.mpr (by omega),row⟩⟩

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.physical_of_collision
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.testedRow_of_collision
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.physicalRow_sound
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.physicalRow_complete
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.discardedThrough_iff
