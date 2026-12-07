import SquareCertificate

namespace SunA154258.SquareCertificate
namespace Range1732051To1732179

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 :=
  by decide +kernel

private theorem p3 : Nat.Prime 3 :=
  by decide +kernel

private theorem p5 : Nat.Prime 5 :=
  by decide +kernel

private theorem p7 : Nat.Prime 7 :=
  by decide +kernel

private theorem p11 : Nat.Prime 11 :=
  by decide +kernel

private theorem p13 : Nat.Prime 13 :=
  by decide +kernel

private theorem p17 : Nat.Prime 17 :=
  by decide +kernel

private theorem p19 : Nat.Prime 19 :=
  by decide +kernel

private theorem p31 : Nat.Prime 31 :=
  by decide +kernel

private theorem p41 : Nat.Prime 41 :=
  by decide +kernel

private theorem p43 : Nat.Prime 43 :=
  by decide +kernel

private theorem p53 : Nat.Prime 53 :=
  by decide +kernel

private theorem p107 : Nat.Prime 107 :=
  certified 107 2 7 [2, 53]
    ⟨p2, p53⟩ (by decide +kernel)

private theorem p131 : Nat.Prime 131 :=
  certified 131 2 8 [2, 5, 13]
    ⟨p2, p5, p13⟩ (by decide +kernel)

private theorem p173 : Nat.Prime 173 :=
  certified 173 2 8 [2, 2, 43]
    ⟨p2, p2, p43⟩ (by decide +kernel)

private theorem p239 : Nat.Prime 239 :=
  certified 239 7 8 [2, 7, 17]
    ⟨p2, p7, p17⟩ (by decide +kernel)

private theorem p251 : Nat.Prime 251 :=
  certified 251 6 8 [2, 5, 5, 5]
    ⟨p2, p5, p5, p5⟩ (by decide +kernel)

private theorem p311 : Nat.Prime 311 :=
  certified 311 17 9 [2, 5, 31]
    ⟨p2, p5, p31⟩ (by decide +kernel)

private theorem p479 : Nat.Prime 479 :=
  certified 479 13 9 [2, 239]
    ⟨p2, p239⟩ (by decide +kernel)

private theorem p617 : Nat.Prime 617 :=
  certified 617 3 10 [2, 2, 2, 7, 11]
    ⟨p2, p2, p2, p7, p11⟩ (by decide +kernel)

private theorem p1039 : Nat.Prime 1039 :=
  certified 1039 3 11 [2, 3, 173]
    ⟨p2, p3, p173⟩ (by decide +kernel)

private theorem p1303 : Nat.Prime 1303 :=
  certified 1303 6 11 [2, 3, 7, 31]
    ⟨p2, p3, p7, p31⟩ (by decide +kernel)

private theorem p1559 : Nat.Prime 1559 :=
  certified 1559 19 11 [2, 19, 41]
    ⟨p2, p19, p41⟩ (by decide +kernel)

private theorem p4001 : Nat.Prime 4001 :=
  certified 4001 3 12 [2, 2, 2, 2, 2, 5, 5, 5]
    ⟨p2, p2, p2, p2, p2, p5, p5, p5⟩ (by decide +kernel)

private theorem p4481 : Nat.Prime 4481 :=
  certified 4481 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7⟩ (by decide +kernel)

private theorem p14411 : Nat.Prime 14411 :=
  certified 14411 2 14 [2, 5, 11, 131]
    ⟨p2, p5, p11, p131⟩ (by decide +kernel)

private theorem p941011 : Nat.Prime 941011 :=
  certified 941011 3 20 [2, 3, 5, 7, 4481]
    ⟨p2, p3, p5, p7, p4481⟩ (by decide +kernel)

private theorem p2873449 : Nat.Prime 2873449 :=
  certified 2873449 13 22 [2, 2, 2, 3, 3, 3, 53, 251]
    ⟨p2, p2, p2, p3, p3, p3, p53, p251⟩ (by decide +kernel)

private theorem p13734421 : Nat.Prime 13734421 :=
  certified 13734421 2 24 [2, 2, 3, 5, 7, 53, 617]
    ⟨p2, p2, p3, p5, p7, p53, p617⟩ (by decide +kernel)

private theorem p157967483 : Nat.Prime 157967483 :=
  certified 157967483 5 28 [2, 19, 1039, 4001]
    ⟨p2, p19, p1039, p4001⟩ (by decide +kernel)

private theorem p394286837569 : Nat.Prime 394286837569 :=
  certified 394286837569 34 39 [2, 2, 2, 2, 2, 2, 3, 13, 157967483]
    ⟨p2, p2, p2, p2, p2, p2, p3, p13, p157967483⟩ (by decide +kernel)

private theorem p495497545561 : Nat.Prime 495497545561 :=
  certified 495497545561 11 39 [2, 2, 2, 3, 3, 5, 479, 2873449]
    ⟨p2, p2, p2, p3, p3, p5, p479, p2873449⟩ (by decide +kernel)

private theorem p495574732921 : Nat.Prime 495574732921 :=
  certified 495574732921 23 39 [2, 2, 2, 3, 5, 19, 107, 1303, 1559]
    ⟨p2, p2, p2, p3, p5, p19, p107, p1303, p1559⟩ (by decide +kernel)

private theorem p1179982625473 : Nat.Prime 1179982625473 :=
  certified 1179982625473 5 41 [2, 2, 2, 2, 2, 2, 3, 3, 7, 311, 941011]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p7, p311, p941011⟩ (by decide +kernel)

private theorem p1187560446187 : Nat.Prime 1187560446187 :=
  certified 1187560446187 3 41 [2, 3, 14411, 13734421]
    ⟨p2, p3, p14411, p13734421⟩ (by decide +kernel)

private def known : List ℕ :=
  [1187560446187, 394286837569, 1179982625473, 495497545561, 495574732921]

private theorem known_primes : known.Forall Nat.Prime :=
  ⟨p1187560446187, p394286837569, p1179982625473, p495497545561, p495574732921⟩

private def rows : List Row :=
  [.witness 1187560446187 10 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 394286837569 61 28, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .composite 809, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 211, .composite 2,
   .composite 3, .composite 2, .composite 467, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1179982625473 49 31, .composite 2,
   .composite 397, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 495497545561 61 16, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 331, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 495574732921 61 8, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 1097, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 113, .composite 2]

private theorem checked : blockCheck known 1732051 rows = true := by decide +kernel

/-- Every prime root in this interval has an explicit genuine odd-prime Fibonacci witness. -/
theorem all_represented (m : ℕ) (lo : 1732051 ≤ m) (hi : m < 1732179)
    (prime : m.Prime) : Represented m :=
  block_sound known known_primes 1732051 rows checked m lo hi prime

#print axioms all_represented
end Range1732051To1732179
end SunA154258.SquareCertificate
