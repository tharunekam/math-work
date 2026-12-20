prelude
import CollisionCoordinates
import AlterationCount

namespace DenseSidon.MixedRadix

/-- A label is discarded precisely when it can be the long label on the left
of a nontrivial collision with nonincreasing heights on both sides. -/
def Coordinates.discard (F : Coordinates) (P : Nat → Prop) (a : Nat) : Prop :=
  ∃ b c d, P b ∧ P c ∧ P d ∧ F.height b≤F.height a ∧ F.height d≤F.height c ∧
    F.word a+F.word b=F.word c+F.word d ∧
    ¬((F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c))

def Coordinates.survives (F : Coordinates) (P : Nat → Prop) (p : Nat) : Prop :=
  P p ∧ ¬ F.discard P p

/-- Deleting this specific set of labels prevents every nontrivial pair sum. -/
theorem Coordinates.survivors_sidon (F : Coordinates) (P : Nat → Prop)
    {a b c d : Nat} (aa : F.survives P a) (bb : F.survives P b) (cc : F.survives P c) (dd : F.survives P d)
    (same : F.word a+F.word b=F.word c+F.word d) :
    (F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c) := by
  have order {u v x y : Nat} (hu : F.survives P u) (hv : P v) (hx : P x) (hy : P y)
      (vu : F.height v≤F.height u) (yx : F.height y≤F.height x)
      (eq : F.word u+F.word v=F.word x+F.word y) :
      (F.word u=F.word x ∧ F.word v=F.word y) ∨ (F.word u=F.word y ∧ F.word v=F.word x) := by
    apply Classical.byContradiction
    intro failure
    exact hu.2 ⟨v,x,y,hv,hx,hy,vu,yx,eq,failure⟩
  by_cases ba : F.height b≤F.height a
  · by_cases dc : F.height d≤F.height c
    · exact order aa bb.1 cc.1 dd.1 ba dc same
    · exact (order aa bb.1 dd.1 cc.1 ba (by omega) (by omega)).elim Or.inr Or.inl
  · by_cases dc : F.height d≤F.height c
    · exact (order bb aa.1 cc.1 dd.1 (by omega) dc (by omega)).elim
        (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    · exact (order bb aa.1 dd.1 cc.1 (by omega) (by omega) (by omega)).elim
        (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩)

def labelCap (k : Nat) := 2^(408*(k*k)/985)

/-- A discarded label of height k has a nonzero divisible witness in a table
with some shorter height s satisfying the strict collision range. -/
theorem Coordinates.discard_has_witness (F : Coordinates) (P : Nat → Prop)
    (grows : ∀ j,2^(2*j+1)<F.q j) (cop : ∀ i j,j<i → Nat.Coprime (F.q i) (F.q j))
    (valid : ∀ p, P p → F.valid p) (positive : ∀ p, P p → 0<p ∧ 0<F.height p)
    (cap : ∀ p, P p → p≤labelCap (F.height p))
    (factor : ∀ a b c d, P a → P b → P c → P d → a*b=c*d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    (labels : Nat → List Nat) (contains : ∀ p, P p → p∈labels (F.height p))
    {a : Nat} (pa : P a) (bad : F.discard P a) :
    let k := F.height a
    ∃ s, s≤k ∧ 577*(s*s)<408*(k*k) ∧
      let lo := (moduli F.q 0 s).prod
      let hi := (moduli F.q s (k-s)).prod
      ∃ w ∈ collisionList lo hi (labelCap k*labelCap s/lo) (labelCap k/hi) (labels s),
        w≠0 ∧ (a:Int) ∣ w := by
  obtain ⟨b,c,d,pb,pc,pd,ba,dc,eq,nontrivial⟩ := bad
  have qp (j : Nat) := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (grows j)
  obtain ⟨sh,lg,low,high⟩ := F.collision_coordinates qp (valid a pa) (valid b pb)
    (valid c pc) (valid d pd) ba dc eq
  let k := F.height a
  let s := F.height b
  let lo := moduli F.q 0 s
  let hi := moduli F.q s (k-s)
  have ac : a≠c := by intro h; subst c; exact nontrivial (Or.inl ⟨rfl,by omega⟩)
  have bd : b≠d := by intro h; subst d; exact nontrivial (Or.inl ⟨by omega,rfl⟩)
  have pr : a*b≠c*d := by
    intro prod
    rcases factor _ _ _ _ pa pb pc pd prod with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nontrivial (Or.inl ⟨rfl,rfl⟩)
    · exact nontrivial (Or.inr ⟨rfl,rfl⟩)
  have ua := cap a pa
  have ub := cap b pb
  have uc := cap c pc
  have ud := cap d pd
  rw [←lg] at uc
  rw [←sh] at ud
  have maxab : max (a*b) (c*d) ≤ labelCap k*labelCap s :=
    Nat.max_le.mpr ⟨Nat.mul_le_mul ua ub,Nat.mul_le_mul uc ud⟩
  have maxac : max c a≤labelCap k := Nat.max_le.mpr ⟨uc,ua⟩
  have lbound : 2^(s*s)<lo.prod := by
    simpa [lo] using (modulus_growth F.q grows 0 s).2 (positive b pb).2
  have hpos : 0<hi.prod := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2))
    (modulus_growth F.q grows s (k-s)).1
  have lpos := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) lbound
  have lsmall := residue_product_bound lo (coprime_moduli _ cop _ _) low pr
  have range := small_height_of_collision lbound (Nat.le_trans lsmall maxab)
    (Nat.le_refl (labelCap k)) (Nat.le_refl (labelCap s))
  refine ⟨s,ba,range,?_⟩
  apply collisionList_covers lo hi (coprime_moduli _ cop _ _) (coprime_moduli _ cop _ _) (positive a pa).1
    bd ac pr low high lpos hpos maxab maxac
  change d ∈ labels (F.height b)
  rw [sh]
  exact contains d pd

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Coordinates.survivors_sidon
#print axioms DenseSidon.MixedRadix.Coordinates.discard_has_witness
