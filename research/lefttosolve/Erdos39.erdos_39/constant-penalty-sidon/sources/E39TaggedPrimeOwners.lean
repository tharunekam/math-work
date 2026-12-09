import E39FoldedHeightTags
import E39ResidueSelection
import Mathlib.Data.Nat.GCD.BigOperators

namespace DenseSidon.MixedRadix.IndexTwelveTags
open PrimeReconstruction

def strongRadix (M : ℕ) := 2*(M*(M-1))+1

def labelTag {K : ℕ} (f : Fin 3 → Fin K → ℕ) (mark : ℕ → Fin K)
    (F : Coordinates) (V : ℕ → ℕ) (p : ℕ) : ℕ :=
  f ⟨threeColor (V (F.height p)),Nat.mod_lt _ (by decide)⟩ (mark p)

def fullWord {K : ℕ} (f : Fin 3 → Fin K → ℕ) (mark : ℕ → Fin K)
    (F : Coordinates) (V : ℕ → ℕ) (p : ℕ) : ℕ :=
  strongRadix K*F.word p+labelTag f mark F V p

/-- The low digit can be read before knowing any of the four heights. -/
theorem full_word_projection {K : ℕ} {f : Fin 3 → Fin K → ℕ} (mark : ℕ → Fin K)
    (good : GoodThree K f) (F : Coordinates) (V : ℕ → ℕ) {a b c d : ℕ}
    (packed : fullWord f mark F V a+fullWord f mark F V b=
      fullWord f mark F V c+fullWord f mark F V d) :
    F.word a+F.word b=F.word c+F.word d ∧
    labelTag f mark F V a+labelTag f mark F V b=labelTag f mark F V c+labelTag f mark F V d := by
  let tag := labelTag f mark F V
  have bd (p : ℕ) : tag p≤K*(K-1) := good.1 _ _
  have cap (p q : ℕ) : tag p+tag q<strongRadix K := by
    have a0 := bd p
    have b0 := bd q
    unfold strongRadix
    omega
  have form (p q : ℕ) : fullWord f mark F V p+fullWord f mark F V q=
      strongRadix K*(F.word p+F.word q)+(tag p+tag q) := by unfold fullWord tag; ring
  rw [form a b,form c d] at packed
  have tags := congrArg (fun n => n%(strongRadix K)) packed
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (cap a b),Nat.mod_eq_of_lt (cap c d)] at tags
  exact ⟨Nat.eq_of_mul_eq_mul_left (by unfold strongRadix; omega) (by omega),tags⟩

private theorem block_units {M : ℕ} (q : ℕ → ℕ) (pos : ∀ j,0<q j)
    (unit : ∀ j,Nat.Coprime M (q j)) (s n : ℕ) :
    0<(moduli q s n).prod ∧ Nat.Coprime M (moduli q s n).prod := by
  induction n with
  | zero => exact ⟨by decide,by simp [moduli]⟩
  | succ n ih => exact ⟨Nat.mul_pos (pos (s+n)) ih.1,(unit (s+n)).mul_right ih.2⟩

noncomputable def strongRow (F : Coordinates) (large : ℕ → Finset ℕ) (small : ℕ → List ℕ)
    (cap : ℕ → ℕ) (M k s : ℕ) (test : ℕ → ℕ → ℤ → ℤ → Prop) : Finset ℕ :=
  let q := M*(moduli F.q 0 s).prod
  let r := M*(moduli F.q s (k-s)).prod
  owners (large k) (small s) q r (cap k*cap s/q) (cap k/r) test

/-- Actual repeated augmented sums first recover the original word sum, which
determines both pairs of heights. The three-color certificate then recovers
both residues. Its strengthened row contains the physical prime owner. -/
theorem hard_owner {M K : ℕ} (hm : 0<M) {f : Fin 3 → Fin K → ℕ} (good : GoodThree K f)
    (mark : ℕ → Fin K)
    {F : Coordinates} {P : ℕ → Prop} {large : ℕ → Finset ℕ}
    {small : ℕ → List ℕ} {cap : ℕ → ℕ} (G : OwnerGeometry F P large small cap)
    (V : ℕ → ℕ) (units : ∀ j,Nat.Coprime M (F.q j))
    (reflects : ∀ x y, P x → P y → mark x=mark y → x%M=y%M)
    {a b c d : ℕ} (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (ba : F.height b≤F.height a) (dc : F.height d≤F.height c)
    (hard : HardRow (V (F.height a)) (V (F.height b)))
    (packed : fullWord f mark F V a+fullWord f mark F V b=fullWord f mark F V c+fullWord f mark F V d)
    (nontrivial : ¬((fullWord f mark F V a=fullWord f mark F V c ∧ fullWord f mark F V b=fullWord f mark F V d) ∨
      (fullWord f mark F V a=fullWord f mark F V d ∧ fullWord f mark F V b=fullWord f mark F V c)))
    {test : ℕ → ℕ → ℤ → ℤ → Prop} (pass : test a d b c) :
    a∈strongRow F large small cap M (F.height a) (F.height b) test := by
  obtain ⟨original,tags⟩ := full_word_projection mark good F V packed
  obtain ⟨sh,lg,low,high⟩ := F.collision_coordinates G.mod_pos
    (G.valid a pa) (G.valid b pb) (G.valid c pc) (G.valid d pd) ba dc original
  let index (p : ℕ) : Fin 3 := ⟨threeColor (V (F.height p)),Nat.mod_lt _ (by decide)⟩
  change f (index a) (mark a)+f (index b) (mark b)=f (index c) (mark c)+f (index d) (mark d) at tags
  have hlarge : index c=index a := Fin.ext (congrArg (fun k => threeColor (V k)) lg.symm)
  have hsmall : index d=index b := Fin.ext (congrArg (fun k => threeColor (V k)) sh.symm)
  rw [hlarge,hsmall] at tags
  have different : index a≠index b := fun h => three_separate hard (congrArg Fin.val h)
  obtain ⟨ha,hb⟩ := good.2 (index a) (index b) different _ _ _ _ tags
  have ac : a≠c := by rintro rfl; exact nontrivial (Or.inl ⟨rfl,by omega⟩)
  have bd : b≠d := by rintro rfl; exact nontrivial (Or.inl ⟨by omega,rfl⟩)
  have pr : a*b≠c*d := by
    intro e
    rcases G.unique_products a b c d pa pb pc pd e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact nontrivial (Or.inl ⟨rfl,rfl⟩)
    · exact nontrivial (Or.inr ⟨rfl,rfl⟩)
  let k:=F.height a
  let s:=F.height b
  let lo:=moduli F.q 0 s
  let hi:=moduli F.q s (k-s)
  have lower := block_units F.q G.mod_pos units 0 s
  have upper := block_units F.q G.mod_pos units s (k-s)
  have ua := G.bounded a pa
  have ub := G.bounded b pb
  have uc := G.bounded c pc
  have ud := G.bounded d pd
  rw [←lg] at uc
  rw [←sh] at ud
  have sc : max (a*b) (c*d)≤cap k*cap s :=
    Nat.max_le.mpr ⟨Nat.mul_le_mul ua ub,Nat.mul_le_mul uc ud⟩
  have hc : max c a≤cap k := Nat.max_le.mpr ⟨uc,ua⟩
  have dd : d∈small s := by change d∈small (F.height b); rw [sh]; exact G.all_small d pd
  exact residue_owners_complete lo hi (coprime_moduli _ G.mod_independent _ _)
    (coprime_moduli _ G.mod_independent _ _) lower.2 upper.2 (G.all_large a pa) dd
    (G.positive a pa) bd ac pr low high (reflects a c pa pc ha) (reflects b d pb pd hb)
    (Nat.mul_pos hm lower.1) (Nat.mul_pos hm upper.1) sc hc pass

/-- Odd prime labels need only m tag positions to impose modulus 2m. -/
def oddMark {m : ℕ} (hm : 0<m) (p : ℕ) : Fin m :=
  ⟨oddIndex m p,by
    have h := Nat.mod_lt p (show 0<2*m by omega)
    unfold oddIndex
    omega⟩

theorem odd_mark_reflects {m : ℕ} (hm : 0<m) {a c : ℕ}
    (ha : a%2=1) (hc : c%2=1) (eq : oddMark hm a=oddMark hm c) :
    a%(2*m)=c%(2*m) := by
  have same : oddIndex m a=oddIndex m c := congrArg Fin.val eq
  rw [(odd_index_spec hm ha).2,(odd_index_spec hm hc).2,same]

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.full_word_projection
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.hard_owner
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.odd_mark_reflects
