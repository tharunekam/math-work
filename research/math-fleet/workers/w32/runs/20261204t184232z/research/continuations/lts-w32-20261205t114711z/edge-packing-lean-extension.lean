
namespace Fleet661

/-- A pair of additive masks with no common nonzero difference has unique
ordered cross-difference representations. -/
theorem crossSub_injOn_of_no_nonzero_common_delta
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
      a - a' = b - b' → a = a') :
    Set.InjOn (fun z : G × G => z.1 - z.2)
      (↑(A ×ˢ B) : Set (G × G)) := by
  intro x hx y hy he
  have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
  have hd : x.1 - y.1 = x.2 - y.2 := by
    calc
      x.1 - y.1 = (x.1 - x.2) - (y.1 - y.2) + (x.2 - y.2) := by abel
      _ = x.2 - y.2 := by rw [he, sub_self, zero_add]
  have ha : x.1 = y.1 := h x.1 hx'.1 y.1 hy'.1 x.2 hx'.2 y.2 hy'.2 hd
  have hb : x.2 = y.2 := sub_eq_zero.mp (by rw [← hd, ha, sub_self])
  exact Prod.ext ha hb

end Fleet661
