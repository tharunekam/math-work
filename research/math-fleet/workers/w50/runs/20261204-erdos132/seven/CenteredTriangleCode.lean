import AnchorGram

namespace Erdos132.Seven

/-- At the four anchors formed by an equilateral triangle and its center,
the three vertex codes are 1, 1 and the diameter parameter. The only
compatible squared center distance is 1 and the diameter parameter is 4. -/
theorem centered_triangle_code
    (y t d e f : ℝ) (hy : 3 < y)
    (ht : t = 1 ∨ t = 3 ∨ t = y) (hd : d = 1 ∨ d = 3 ∨ d = y)
    (he : e = 1 ∨ e = 3 ∨ e = y) (hf : f = 1 ∨ f = 3 ∨ f = y)
    (hs : d+e+f = 3*(t+1))
    (hq : (d-t-1)^2+(e-t-1)^2+(f-t-1)^2 = 6*t) :
    t = 1 ∧ y = 4 ∧
      ((d = 1 ∧ e = 1 ∧ f = y) ∨ (d = 1 ∧ e = y ∧ f = 1) ∨
       (d = y ∧ e = 1 ∧ f = 1)) := by
  have hm := congrArg (fun z : ℝ => z*y) hs
  rcases ht with ht | ht | ht <;> rcases hd with hd | hd | hd <;>
    rcases he with he | he | he <;> rcases hf with hf | hf | hf <;>
    subst t <;> subst d <;> subst e <;> subst f <;>
    first
      | (exfalso; linarith only [hs,hy])
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         norm_num at hq ⊢)
      | (exfalso; linarith only [hs,hm,hq,hy])

end Erdos132.Seven
#print axioms Erdos132.Seven.centered_triangle_code
