import E128Session82f0.FullExplicit.Support

/- Session sess-20261211-2255-82f0. Constant-size assembly of two fully
proved children. The split condition is discharged by the real linear order;
it is not an additional hypothesis of the parent theorem. This helper is
separate from the frozen literal leaf samples and requires its own strict
compile, fresh kernel replay, exact-type guard and named-axiom audit. -/

set_option autoImplicit false

namespace E128Session82f0.FullExplicit

open E128Session82f0.Compact

theorem split_sound {r : ℕ} (s : LinearSystem r) (a : IVec) (b : ℤ) (g : Graph)
    (hge : ∀ w : W, (∀ i, 0 ≤ w i) → (s.append a b).Holds w → Good g w)
    (hle : ∀ w : W, (∀ i, 0 ≤ w i) →
      (s.append (fun i => -a i) (-b)).Holds w → Good g w) :
    ∀ w : W, (∀ i, 0 ≤ w i) → s.Holds w → Good g w := by
  intro w hw hs
  rcases le_total 0 (lin (affine40 a b) w) with hge' | hle'
  · exact hge w hw (s.append_holds a b w hs hge')
  · have hn : 0 ≤ lin (affine40 (fun i => -a i) (-b)) w := by
      rw [lin_affine40_neg]
      exact neg_nonneg.mpr hle'
    exact hle w hw (s.append_holds (fun i => -a i) (-b) w hs hn)

end E128Session82f0.FullExplicit
