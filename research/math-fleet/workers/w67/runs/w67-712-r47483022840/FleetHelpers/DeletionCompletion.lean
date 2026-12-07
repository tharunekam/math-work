import Mathlib

namespace FleetHelpers.DeletionCompletion

theorem local_budget {gap incoming extra opposite q paid g p loss : ℝ}
    (hgap : gap ≤ 6*q-3*incoming-8*loss) (hcover : q ≤ opposite+paid)
    (hloss : loss = p*g+opposite+extra) :
    gap+3*incoming+2*opposite+8*extra ≤ 6*paid-8*p*g := by
  nlinarith only [hgap,hcover,hloss]

theorem incident_marginal {gap incoming extra opposite paid g p cap : ℝ}
    (hi : 0 ≤ incoming) (he : 0 ≤ extra) (ho : 0 ≤ opposite)
    (h : gap+3*incoming+2*opposite+8*extra ≤ 6*paid-8*p*g)
    (hcap : paid ≤ cap*g) : gap ≤ (6*cap-8*p)*g := by
  nlinarith only [hi,he,ho,h,hcap]

theorem completing_face {ι : Type*} (faces : Finset ι) (w C : ι → ℝ) (p : ℝ)
    (hw : ∀ f ∈ faces, 0 ≤ w f)
    (h : 0 < faces.sum (fun f => (6*C f-8*p)*w f)) :
    ∃ f ∈ faces, 4*p/3 < C f := by
  by_contra! hn
  have hs : faces.sum (fun f => (6*C f-8*p)*w f) ≤ 0 := Finset.sum_nonpos
    (fun f hf => mul_nonpos_of_nonpos_of_nonneg (by linarith [hn f hf]) (hw f hf))
  linarith

end FleetHelpers.DeletionCompletion
