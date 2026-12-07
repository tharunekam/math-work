import AdjacentCertificate


namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p2 : Nat.Prime 2 :=
  by decide +kernel

theorem p3 : Nat.Prime 3 :=
  by decide +kernel

theorem p5 : Nat.Prime 5 :=
  by decide +kernel

theorem p7 : Nat.Prime 7 :=
  by decide +kernel

theorem p11 : Nat.Prime 11 :=
  by decide +kernel

theorem p13 : Nat.Prime 13 :=
  by decide +kernel

theorem p17 : Nat.Prime 17 :=
  by decide +kernel

theorem p19 : Nat.Prime 19 :=
  by decide +kernel

theorem p23 : Nat.Prime 23 :=
  by decide +kernel

theorem p29 : Nat.Prime 29 :=
  by decide +kernel

theorem p31 : Nat.Prime 31 :=
  by decide +kernel

theorem p37 : Nat.Prime 37 :=
  by decide +kernel

theorem p43 : Nat.Prime 43 :=
  by decide +kernel

theorem p53 : Nat.Prime 53 :=
  by decide +kernel

theorem p59 : Nat.Prime 59 :=
  by decide +kernel

theorem p61 : Nat.Prime 61 :=
  by decide +kernel

theorem p71 : Nat.Prime 71 :=
  by decide +kernel

theorem p73 : Nat.Prime 73 :=
  by decide +kernel

theorem p97 : Nat.Prime 97 :=
  by decide +kernel


end AdjacentPilot
end SunA154258.SquareCertificate

namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p101 : Nat.Prime 101 :=
  certified 101 2 7 [2, 2, 5, 5]
    ⟨p2, p2, p5, p5⟩ (by decide +kernel)

theorem p107 : Nat.Prime 107 :=
  certified 107 2 7 [2, 53]
    ⟨p2, p53⟩ (by decide +kernel)

theorem p139 : Nat.Prime 139 :=
  certified 139 2 8 [2, 3, 23]
    ⟨p2, p3, p23⟩ (by decide +kernel)

theorem p173 : Nat.Prime 173 :=
  certified 173 2 8 [2, 2, 43]
    ⟨p2, p2, p43⟩ (by decide +kernel)

theorem p229 : Nat.Prime 229 :=
  certified 229 6 8 [2, 2, 3, 19]
    ⟨p2, p2, p3, p19⟩ (by decide +kernel)

theorem p241 : Nat.Prime 241 :=
  certified 241 7 8 [2, 2, 2, 2, 3, 5]
    ⟨p2, p2, p2, p2, p3, p5⟩ (by decide +kernel)

theorem p373 : Nat.Prime 373 :=
  certified 373 2 9 [2, 2, 3, 31]
    ⟨p2, p2, p3, p31⟩ (by decide +kernel)

theorem p419 : Nat.Prime 419 :=
  certified 419 2 9 [2, 11, 19]
    ⟨p2, p11, p19⟩ (by decide +kernel)

theorem p521 : Nat.Prime 521 :=
  certified 521 3 10 [2, 2, 2, 5, 13]
    ⟨p2, p2, p2, p5, p13⟩ (by decide +kernel)

theorem p683 : Nat.Prime 683 :=
  certified 683 5 10 [2, 11, 31]
    ⟨p2, p11, p31⟩ (by decide +kernel)

theorem p733 : Nat.Prime 733 :=
  certified 733 6 10 [2, 2, 3, 61]
    ⟨p2, p2, p3, p61⟩ (by decide +kernel)

theorem p743 : Nat.Prime 743 :=
  certified 743 5 10 [2, 7, 53]
    ⟨p2, p7, p53⟩ (by decide +kernel)

theorem p953 : Nat.Prime 953 :=
  certified 953 3 10 [2, 2, 2, 7, 17]
    ⟨p2, p2, p2, p7, p17⟩ (by decide +kernel)

theorem p1063 : Nat.Prime 1063 :=
  certified 1063 3 11 [2, 3, 3, 59]
    ⟨p2, p3, p3, p59⟩ (by decide +kernel)

theorem p1103 : Nat.Prime 1103 :=
  certified 1103 5 11 [2, 19, 29]
    ⟨p2, p19, p29⟩ (by decide +kernel)

theorem p1327 : Nat.Prime 1327 :=
  certified 1327 3 11 [2, 3, 13, 17]
    ⟨p2, p3, p13, p17⟩ (by decide +kernel)

theorem p1847 : Nat.Prime 1847 :=
  certified 1847 5 11 [2, 13, 71]
    ⟨p2, p13, p71⟩ (by decide +kernel)

theorem p2801 : Nat.Prime 2801 :=
  certified 2801 3 12 [2, 2, 2, 2, 5, 5, 7]
    ⟨p2, p2, p2, p2, p5, p5, p7⟩ (by decide +kernel)

theorem p3469 : Nat.Prime 3469 :=
  certified 3469 2 12 [2, 2, 3, 17, 17]
    ⟨p2, p2, p3, p17, p17⟩ (by decide +kernel)

theorem p3719 : Nat.Prime 3719 :=
  certified 3719 7 12 [2, 11, 13, 13]
    ⟨p2, p11, p13, p13⟩ (by decide +kernel)

theorem p4481 : Nat.Prime 4481 :=
  certified 4481 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7⟩ (by decide +kernel)

theorem p9397 : Nat.Prime 9397 :=
  certified 9397 2 14 [2, 2, 3, 3, 3, 3, 29]
    ⟨p2, p2, p3, p3, p3, p3, p29⟩ (by decide +kernel)

theorem p10193 : Nat.Prime 10193 :=
  certified 10193 3 14 [2, 2, 2, 2, 7, 7, 13]
    ⟨p2, p2, p2, p2, p7, p7, p13⟩ (by decide +kernel)

theorem p11447 : Nat.Prime 11447 :=
  certified 11447 5 14 [2, 59, 97]
    ⟨p2, p59, p97⟩ (by decide +kernel)

theorem p11827 : Nat.Prime 11827 :=
  certified 11827 2 14 [2, 3, 3, 3, 3, 73]
    ⟨p2, p3, p3, p3, p3, p73⟩ (by decide +kernel)

theorem p22193 : Nat.Prime 22193 :=
  certified 22193 3 15 [2, 2, 2, 2, 19, 73]
    ⟨p2, p2, p2, p2, p19, p73⟩ (by decide +kernel)


end AdjacentPilot
end SunA154258.SquareCertificate

namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p839 : Nat.Prime 839 :=
  certified 839 11 10 [2, 419]
    ⟨p2, p419⟩ (by decide +kernel)

theorem p1367 : Nat.Prime 1367 :=
  certified 1367 5 11 [2, 683]
    ⟨p2, p683⟩ (by decide +kernel)

theorem p1669 : Nat.Prime 1669 :=
  certified 1669 2 11 [2, 2, 3, 139]
    ⟨p2, p2, p3, p139⟩ (by decide +kernel)

theorem p2207 : Nat.Prime 2207 :=
  certified 2207 5 12 [2, 1103]
    ⟨p2, p1103⟩ (by decide +kernel)

theorem p5039 : Nat.Prime 5039 :=
  certified 5039 11 13 [2, 11, 229]
    ⟨p2, p11, p229⟩ (by decide +kernel)

theorem p5303 : Nat.Prime 5303 :=
  certified 5303 5 13 [2, 11, 241]
    ⟨p2, p11, p241⟩ (by decide +kernel)

theorem p5309 : Nat.Prime 5309 :=
  certified 5309 2 13 [2, 2, 1327]
    ⟨p2, p2, p1327⟩ (by decide +kernel)

theorem p6229 : Nat.Prime 6229 :=
  certified 6229 2 13 [2, 2, 3, 3, 173]
    ⟨p2, p2, p3, p3, p173⟩ (by decide +kernel)

theorem p6869 : Nat.Prime 6869 :=
  certified 6869 2 13 [2, 2, 17, 101]
    ⟨p2, p2, p17, p101⟩ (by decide +kernel)

theorem p7919 : Nat.Prime 7919 :=
  certified 7919 7 13 [2, 37, 107]
    ⟨p2, p37, p107⟩ (by decide +kernel)

theorem p12757 : Nat.Prime 12757 :=
  certified 12757 2 14 [2, 2, 3, 1063]
    ⟨p2, p2, p3, p1063⟩ (by decide +kernel)

theorem p16127 : Nat.Prime 16127 :=
  certified 16127 5 14 [2, 11, 733]
    ⟨p2, p11, p733⟩ (by decide +kernel)

theorem p17159 : Nat.Prime 17159 :=
  certified 17159 7 15 [2, 23, 373]
    ⟨p2, p23, p373⟩ (by decide +kernel)

theorem p18757 : Nat.Prime 18757 :=
  certified 18757 2 15 [2, 2, 3, 3, 521]
    ⟨p2, p2, p3, p3, p521⟩ (by decide +kernel)

theorem p19319 : Nat.Prime 19319 :=
  certified 19319 11 15 [2, 13, 743]
    ⟨p2, p13, p743⟩ (by decide +kernel)


end AdjacentPilot
end SunA154258.SquareCertificate

namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p10607 : Nat.Prime 10607 :=
  certified 10607 5 14 [2, 5303]
    ⟨p2, p5303⟩ (by decide +kernel)


end AdjacentPilot
end SunA154258.SquareCertificate

namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known23 : List ℕ := [521, 839, 953, 1367, 1669, 1847, 2207, 2801, 3469, 3719, 4481, 5039, 5309, 6229, 6869, 7919, 9397, 10193, 10607, 11447, 11827, 12757, 16127, 17159, 18757, 19319, 22193]
private theorem primes23 : known23.Forall Nat.Prime :=
  ⟨p521, p839, p953, p1367, p1669, p1847, p2207, p2801, p3469, p3719, p4481, p5039, p5309, p6229, p6869, p7919, p9397, p10193, p10607, p11447, p11827, p12757, p16127, p17159, p18757, p19319, p22193⟩

private def rows23 : List Row :=
  [.witness 521 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 839 4 2, .composite 2, .witness 953 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1367 4 2,
   .composite 2, .composite 3, .composite 2, .witness 1669 5 4, .composite 2,
   .witness 1847 4 2, .composite 2, .composite 3, .composite 2, .witness 2207 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2801 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3469 5 4, .composite 2, .witness 3719 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 4481 2 4,
   .composite 2, .composite 3, .composite 2, .witness 5039 4 2, .composite 2,
   .witness 5309 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 6229 5 4, .composite 2, .composite 3, .composite 2,
   .witness 6869 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 7919 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 9397 5 4,
   .composite 2, .composite 3, .composite 2, .witness 10193 2 4, .composite 2,
   .witness 10607 4 2, .composite 2, .composite 3, .composite 2, .witness 11447 4 2,
   .composite 2, .witness 11827 10 2, .composite 2, .composite 3, .composite 2,
   .witness 12757 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 16127 4 2,
   .composite 2, .composite 3, .composite 2, .witness 17159 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 18757 5 4,
   .composite 2, .witness 19319 4 2, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 22193 2 4, .composite 2]

private theorem checked23 : adjacentBlockCheck known23 23 rows23 = true := by decide +kernel
private theorem block23 (m : ℕ) (low : 23 ≤ m) (high : m < 151)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known23 primes23 23 rows23 checked23 m low high prime

theorem group23 (m : ℕ) (low : 23 ≤ m) (high : m < 151)
    (prime : m.Prime) : AdjacentRepresented m := by
  exact block23 m low high prime


end AdjacentPilot
end SunA154258.SquareCertificate

namespace SunA154258.SquareCertificate
namespace AdjacentPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem all_represented (m : ℕ) (low : 23 ≤ m) (high : m < 151)
    (prime : m.Prime) : AdjacentRepresented m := by
  exact group23 m low high prime

#print axioms all_represented

end AdjacentPilot
end SunA154258.SquareCertificate
