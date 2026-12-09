import GreedyProfile
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Counting obstruction for using a single residue class to fill a gap
before a dense cyclic Sidon block. -/

namespace DenseSidon.Blocks
open DenseSidon.Greedy

/-- An ordered pair in Q is recovered from its sum and the order of its entries. -/
theorem ordered_sum_count (Q : Finset ℕ) (D : ℕ) (bound : ∀ x∈Q, x≤D)
    (sidon : Sidon (fun x => x∈Q)) : Q.card^2 ≤ 4*D+2 := by
  classical
  let code (z : ℕ × ℕ) := 2*(z.1+z.2) + (if z.1≤z.2 then 0 else 1)
  have unique : Set.InjOn code ((Q.product Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have ha := (Finset.mem_product.mp hab).1
    have hb := (Finset.mem_product.mp hab).2
    have hc := (Finset.mem_product.mp hcd).1
    have hd := (Finset.mem_product.mp hcd).2
    change 2*(a+b)+(if a≤b then 0 else 1) = 2*(c+d)+(if c≤d then 0 else 1) at he
    split at he <;> split at he <;>
      rcases sidon a b c d ha hb hc hd (by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      apply Prod.ext <;> dsimp <;> omega
  have sub : (Q.product Q).image code ⊆ Finset.range (4*D+2) := by
    intro v hv
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have la := bound a ha
    have lb := bound b hb
    apply Finset.mem_range.mpr
    change 2*(a+b)+(if a≤b then 0 else 1)<4*D+2
    split <;> omega
  calc
    Q.card^2 = (Q.product Q).card := by simp [pow_two]
    _ = ((Q.product Q).image code).card := (Finset.card_image_of_injOn unique).symm
    _ ≤ (Finset.range (4*D+2)).card := Finset.card_le_card sub
    _ = 4*D+2 := Finset.card_range _

/-- At cutoff p*m² a single fiber contributes at most 2m points beyond any finite exceptional set. -/
theorem single_residue_with_exceptions (A F : Finset ℕ) (p r m : ℕ)
    (hp : 0<p) (hm : 0<m)
    (bound : ∀ x∈A, x≤p*m^2)
    (fiber : ∀ x∈A, x∉F → x%p=r)
    (sidon : Sidon (fun x => x∈A)) : A.card ≤ F.card+2*m := by
  classical
  let R := A \ F
  let Q := R.image (fun x => x/p)
  have rep {x : ℕ} (hx : x∈R) : p*(x/p)+r=x := by
    have mem := Finset.mem_sdiff.mp hx
    have modEq := fiber x mem.1 mem.2
    simpa only [modEq] using Nat.div_add_mod x p
  have uniq : Set.InjOn (fun x : ℕ => x/p) (R : Set ℕ) := by
    intro x hx y hy eq
    have h1 := rep hx
    have h2 := rep hy
    rw [eq] at h1
    omega
  have qbound (a : ℕ) (ha : a∈Q) : a≤m^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    calc
      x/p ≤ (p*m^2)/p := Nat.div_le_div_right (bound x (Finset.mem_sdiff.mp hx).1)
      _ = m^2 := Nat.mul_div_cancel_left _ hp
  have qs : Sidon (fun x => x∈Q) := by
    intro a b c d ha hb hc hd eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
    have sums := congrArg (p*·) eq
    simp only [Nat.mul_add] at sums
    have xrep := rep hx
    have yrep := rep hy
    have zrep := rep hz
    have wrep := rep hw
    have same : x+y=z+w := by omega
    rcases sidon x y z w (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
        (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hw).1 same with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have qq := ordered_sum_count Q (m^2) qbound qs
  have qcard : Q.card≤2*m := by
    by_contra! h
    have larger := Nat.pow_le_pow_left (show 2*m+1≤Q.card by omega) 2
    nlinarith
  have rc : Q.card = R.card := Finset.card_image_of_injOn uniq
  have cover : A ⊆ F ∪ R := by
    intro x hx
    by_cases h : x∈F
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le F R)
  omega

/-- With at most m exceptional points, one fiber supports at most 3m points. -/
theorem single_residue_prefix_bound (A F : Finset ℕ) (p r m : ℕ)
    (hp : 0<p) (hm : 0<m) (small : F.card ≤ m)
    (bound : ∀ x∈A, x≤p*m^2)
    (fiber : ∀ x∈A, x∉F → x%p=r)
    (sidon : Sidon (fun x => x∈A)) : A.card ≤ 3*m := by
  have h := single_residue_with_exceptions A F p r m hp hm bound fiber sidon
  omega

/-- A uniform quartic estimate at this test cutoff forces p ≤ 81*C*m².
A single residue fiber therefore cannot bridge an unbounded ratio p/m². -/
theorem single_residue_quartic_obstruction (A F : Finset ℕ) (p r m C : ℕ)
    (hp : 0<p) (hm : 0<m) (small : F.card≤m)
    (bound : ∀ x∈A, x≤p*m^2) (fiber : ∀ x∈A, x∉F → x%p=r)
    (sidon : Sidon (fun x => x∈A)) (quartic : p*m^2≤C*A.card^4) :
    p≤81*C*m^2 := by
  have count := single_residue_prefix_bound A F p r m hp hm small bound fiber sidon
  have total : p*m^2 ≤ (81*C*m^2)*m^2 := calc
    p*m^2 ≤ C*A.card^4 := quartic
    _ ≤ C*(3*m)^4 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left count 4)
    _ = (81*C*m^2)*m^2 := by ring
  by_contra! bad
  have lt := Nat.mul_lt_mul_of_pos_right bad (pow_pos hm 2)
  omega

/-- At a common cutoff each permitted residue class has its own 2t bound. -/
theorem residue_family_prefix_bound (A F R : Finset ℕ) (p t : ℕ)
    (hp : 0<p) (ht : 0<t) (bound : ∀ x∈A, x≤p*t^2)
    (cover : ∀ x∈A, x∉F → x%p∈R) (sidon : Sidon (fun x => x∈A)) :
    A.card ≤ F.card + R.card*(2*t) := by
  classical
  let B (r : ℕ) := A.filter (fun x => x%p=r)
  have each (r : ℕ) : (B r).card ≤ 2*t := by
    have small := single_residue_with_exceptions (B r) ∅ p r t hp ht
      (fun x hx => bound x (Finset.mem_filter.mp hx).1)
      (fun _ hx _ => (Finset.mem_filter.mp hx).2)
      (fun a b c d ha hb hc hd eq => sidon a b c d (Finset.mem_filter.mp ha).1
        (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 eq)
    simpa using small
  have sub : A ⊆ F ∪ R.biUnion B := by
    intro x hx
    by_cases hF : x∈F
    · exact Finset.mem_union_left _ hF
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x%p,cover x hx hF,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)
  calc
    A.card ≤ (F ∪ R.biUnion B).card := Finset.card_le_card sub
    _ ≤ F.card + (R.biUnion B).card := Finset.card_union_le _ _
    _ ≤ F.card + R.card*(2*t) := Nat.add_le_add_left
      (Finset.card_biUnion_le_card_mul R B (2*t) (fun r _ => each r)) _

/-- Optimizing the test cutoff to p*⌊m/|R|⌋² makes the loss quadratic in
the number of residue classes. In particular a bounded family of classes
cannot bridge an unbounded p/m² ratio with fixed quartic constant C. -/
theorem residue_family_quartic_obstruction (A F R : Finset ℕ) (p m C : ℕ)
    (hp : 0<p) (hr : 0<R.card) (fit : R.card≤m) (small : F.card≤m)
    (bound : ∀ x∈A, x≤p*(m/R.card)^2) (cover : ∀ x∈A, x∉F → x%p∈R)
    (sidon : Sidon (fun x => x∈A)) (quartic : p*(m/R.card)^2 ≤ C*A.card^4) :
    p ≤ 324*C*R.card^2*m^2 := by
  let t := m/R.card
  have ht : 0<t := by
    first | exact Nat.div_pos fit hr | exact Nat.div_pos hr fit
  have prod : R.card*t ≤ m := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self m R.card
  have rem := Nat.mod_lt m hr
  have parts := Nat.div_add_mod m R.card
  change R.card*t + m%R.card = m at parts
  have term : R.card ≤ R.card*t := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left R.card (show 1≤t by omega)
  have twice : m ≤ 2*(R.card*t) := by omega
  have total := residue_family_prefix_bound A F R p t hp ht bound cover sidon
  have count : A.card ≤ 3*m := by
    rw [show R.card*(2*t)=2*(R.card*t) by ring] at total
    omega
  have factor := Nat.pow_le_pow_left twice 2
  have all : p*t^2 ≤ (324*C*R.card^2*m^2)*t^2 := calc
    p*t^2 ≤ C*A.card^4 := quartic
    _ ≤ C*(3*m)^4 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left count 4)
    _ = (81*C*m^2)*m^2 := by ring
    _ ≤ (81*C*m^2)*(2*(R.card*t))^2 := Nat.mul_le_mul_left _ factor
    _ = (324*C*R.card^2*m^2)*t^2 := by ring
  by_contra! bad
  have lt := Nat.mul_lt_mul_of_pos_right bad (pow_pos ht 2)
  omega

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.ordered_sum_count
#print axioms DenseSidon.Blocks.single_residue_prefix_bound
#print axioms DenseSidon.Blocks.single_residue_quartic_obstruction

#print axioms DenseSidon.Blocks.residue_family_prefix_bound
#print axioms DenseSidon.Blocks.residue_family_quartic_obstruction
