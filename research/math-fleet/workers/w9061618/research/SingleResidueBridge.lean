import GreedyProfile
import Mathlib.Data.Finset.Prod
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

/-- At cutoff p*m², at most m exceptional points and one modular fiber
can support at most 3m Sidon points. -/
theorem single_residue_prefix_bound (A F : Finset ℕ) (p r m : ℕ)
    (hp : 0<p) (hm : 0<m) (small : F.card ≤ m)
    (bound : ∀ x∈A, x≤p*m^2)
    (fiber : ∀ x∈A, x∉F → x%p=r)
    (sidon : Sidon (fun x => x∈A)) : A.card ≤ 3*m := by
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

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.ordered_sum_count
#print axioms DenseSidon.Blocks.single_residue_prefix_bound
#print axioms DenseSidon.Blocks.single_residue_quartic_obstruction
