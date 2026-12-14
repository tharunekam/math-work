import E128Session1a4f.Compact.Tree

/-!
Session sess-20261214-0605-46fb. Semantic assembly for the owned D2 donor.

Adapted from the accepted session82f0 FullExplicit.Support and
FullExplicit.Assemble helpers. The dimension14 Compact interface is credited
to session1a4f; the original donor/certificate framework is credited to
W9061604, W160, W17, @AmfixXx and @sanchan.

Each child premise is a complete semantic core over its exact signed append
system. The real linear order discharges the split when forming the parent.
Rows and beta are arbitrary integers, including integer encodings of rational
splits prepared by the exact generator. This module supplies no leaf, complete
core, donor theorem, or certificate witness.
-/

set_option autoImplicit false

namespace E128Session46fb.D2Assemble

open E128Session1a4f.Compact

/-- A literal leaf system may replace its append chain only after both finite
fields have been proved equal. No numerical or native check is used here. -/
theorem system_ext {m : ℕ} (s t : LinearSystem m)
    (hrow : ∀ i j, s.row i j = t.row i j)
    (hbeta : ∀ i, s.beta i = t.beta i) : s = t := by
  cases s with
  | mk sr sb =>
      cases t with
      | mk tr tb =>
          have hr : sr = tr := funext fun i => funext fun j => hrow i j
          have hb : sb = tb := funext fun i => hbeta i
          cases hr
          cases hb
          rfl

/-- Two complete child cores cover the parent. The signed appended rows
remain exact, and neither side of the split remains a parent hypothesis. -/
theorem split_sound {m : ℕ} (s : LinearSystem m) (a : IVec) (b : ℤ) (g : Graph)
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

end E128Session46fb.D2Assemble
