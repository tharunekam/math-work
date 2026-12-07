import AdjacentCertificate
import SquareAdjacentStripPrimesD02S122
import SquareAdjacentStripPrimesD03S179
import SquareAdjacentStripPrimesD04S110
import SquareAdjacentStripPrimesD05S038
import SquareAdjacentStripPrimesD06S009
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1384471 : List ℕ := [1916776563521, 1916837479397, 1916843018813, 1916859632521, 1917009162701]
private theorem primes1384471 : known1384471.Forall Nat.Prime :=
  ⟨p1916776563521, p1916837479397, p1916843018813, p1916859632521, p1917009162701⟩

private def rows1384471 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1916776563521 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 349, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1916837479397 17 4, .composite 2,
   .witness 1916843018813 8 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1916859632521 11 8, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 487, .composite 2, .composite 269, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1917009162701 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 607, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 157, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 167, .composite 2]

private theorem checked1384471 : adjacentBlockCheck known1384471 1384471 rows1384471 = true := by decide +kernel
private theorem block1384471 (m : ℕ) (low : 1384471 ≤ m) (high : m < 1384599)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1384471 primes1384471 1384471 rows1384471 checked1384471 m low high prime

private def known1384599 : List ℕ := [1917119929199, 1917153159749, 1917169775141, 1917203006149, 1917286084751, 1917319316833, 1917335932513, 1917385781789, 1917391320599, 1917424553467, 1917441170011]
private theorem primes1384599 : known1384599.Forall Nat.Prime :=
  ⟨p1917119929199, p1917153159749, p1917169775141, p1917203006149, p1917286084751, p1917319316833, p1917335932513, p1917385781789, p1917391320599, p1917424553467, p1917441170011⟩

private def rows1384599 : List Row :=
  [.composite 3, .composite 2, .witness 1917119929199 4 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .witness 1917153159749 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1917169775141 7 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 109, .composite 2,
   .composite 3, .composite 2, .witness 1917203006149 5 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 733, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 149, .composite 2,
   .composite 3, .composite 2, .witness 1917286084751 4 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1917319316833 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1917335932513 11 8, .composite 2, .composite 127, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 107, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .witness 1917385781789 7 4, .composite 2,
   .witness 1917391320599 4 2, .composite 2, .composite 3, .composite 2, .composite 619,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 953, .composite 2, .witness 1917424553467 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1917441170011 10 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 277,
   .composite 2, .composite 3, .composite 2]

private theorem checked1384599 : adjacentBlockCheck known1384599 1384599 rows1384599 = true := by decide +kernel
private theorem block1384599 (m : ℕ) (low : 1384599 ≤ m) (high : m < 1384727)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1384599 primes1384599 1384599 rows1384599 checked1384599 m low high prime

private def known1384727 : List ℕ := [1917468864527, 1917507637061, 1917618417959, 1917635035343, 1917707044873, 1917751359239, 1917790134629, 1917801213397, 1917806752781]
private theorem primes1384727 : known1384727.Forall Nat.Prime :=
  ⟨p1917468864527, p1917507637061, p1917618417959, p1917635035343, p1917707044873, p1917751359239, p1917790134629, p1917801213397, p1917806752781⟩

private def rows1384727 : List Row :=
  [.witness 1917468864527 4 2, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 1917507637061 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 1153, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 503, .composite 2, .composite 3,
   .composite 2, .composite 229, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 1013,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 1917618417959 4 2,
   .composite 2, .composite 877, .composite 2, .composite 3, .composite 2,
   .witness 1917635035343 4 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 211, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .witness 1917707044873 11 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 353, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1917751359239 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 199,
   .composite 2, .witness 1917790134629 7 4, .composite 2, .composite 3, .composite 2,
   .witness 1917801213397 5 4, .composite 2, .witness 1917806752781 7 4, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1384727 : adjacentBlockCheck known1384727 1384727 rows1384727 = true := by decide +kernel
private theorem block1384727 (m : ℕ) (low : 1384727 ≤ m) (high : m < 1384855)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1384727 primes1384727 1384727 rows1384727 checked1384727 m low high prime

private def known1384855 : List ℕ := [1917839989301, 1917889844621, 1917972938257, 1917984017507, 1918000636393, 1918006176001, 1918050493781, 1918089272389, 1918116971501, 1918122511273, 1918166830421]
private theorem primes1384855 : known1384855.Forall Nat.Prime :=
  ⟨p1917839989301, p1917889844621, p1917972938257, p1917984017507, p1918000636393, p1918006176001, p1918050493781, p1918089272389, p1918116971501, p1918122511273, p1918166830421⟩

private def rows1384855 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1917839989301 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1917889844621 7 4,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 157, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .witness 1917972938257 2 5,
   .composite 2, .composite 3, .composite 2, .witness 1917984017507 10 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1918000636393 2 7,
   .composite 2, .witness 1918006176001 13 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 167, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1918050493781 8 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .witness 1918089272389 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1918116971501 7 4, .composite 2, .witness 1918122511273 11 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 769,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1918166830421 7 4,
   .composite 2, .composite 13, .composite 2]

private theorem checked1384855 : adjacentBlockCheck known1384855 1384855 rows1384855 = true := by decide +kernel
private theorem block1384855 (m : ℕ) (low : 1384855 ≤ m) (high : m < 1384983)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1384855 primes1384855 1384855 rows1384855 checked1384855 m low high prime

private def known1384983 : List ℕ := [1918205609809, 1918233309841, 1918249930073, 1918272090281, 1918288710467, 1918333031477, 1918366272593, 1918382893187, 1918421675021, 1918438295759, 1918482618209, 1918499239799, 1918504780139]
private theorem primes1384983 : known1384983.Forall Nat.Prime :=
  ⟨p1918205609809, p1918233309841, p1918249930073, p1918272090281, p1918288710467, p1918333031477, p1918366272593, p1918382893187, p1918421675021, p1918438295759, p1918482618209, p1918499239799, p1918504780139⟩

private def rows1384983 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 1918205609809 13 4, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1918233309841 2 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1918249930073 2 4, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1918272090281 2 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1918288710467 10 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1918333031477 8 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 983,
   .composite 2, .composite 3, .composite 2, .witness 1918366272593 2 4, .composite 2,
   .composite 223, .composite 2, .composite 3, .composite 2, .witness 1918382893187 10 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1918421675021 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1918438295759 4 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 1063, .composite 2, .composite 3, .composite 2,
   .witness 1918482618209 2 8, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1918499239799 4 2, .composite 2, .witness 1918504780139 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2]

private theorem checked1384983 : adjacentBlockCheck known1384983 1384983 rows1384983 = true := by decide +kernel
private theorem block1384983 (m : ℕ) (low : 1384983 ≤ m) (high : m < 1385111)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1384983 primes1384983 1384983 rows1384983 checked1384983 m low high prime

private def known1385111 : List ℕ := [1918538022691, 1918549103663, 1918632211597, 1918637752033, 1918698699187, 1918720862029, 1918731943463, 1918754106461, 1918787351197, 1918815055361]
private theorem primes1385111 : known1385111.Forall Nat.Prime :=
  ⟨p1918538022691, p1918549103663, p1918632211597, p1918637752033, p1918698699187, p1918720862029, p1918731943463, p1918754106461, p1918787351197, p1918815055361⟩

private def rows1385111 : List Row :=
  [.composite 7, .composite 2, .witness 1918538022691 10 5, .composite 2, .composite 3,
   .composite 2, .witness 1918549103663 4 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 151, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 1109, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 1918632211597 5 4, .composite 2, .witness 1918637752033 2 7, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 193, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1918698699187 10 2, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 1918720862029 5 4, .composite 2,
   .composite 3, .composite 2, .witness 1918731943463 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1918754106461 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 641, .composite 2, .witness 1918787351197 5 4, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1918815055361 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 647, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1385111 : adjacentBlockCheck known1385111 1385111 rows1385111 = true := by decide +kernel
private theorem block1385111 (m : ℕ) (low : 1385111 ≤ m) (high : m < 1385239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385111 primes1385111 1385111 rows1385111 checked1385111 m low high prime

private def known1385239 : List ℕ := [1918981284361, 1919020072367, 1919031154627, 1919053319399, 1919064401783, 1919130896927, 1919147520649, 1919169686111]
private theorem primes1385239 : known1385239.Forall Nat.Prime :=
  ⟨p1918981284361, p1919020072367, p1919031154627, p1919053319399, p1919064401783, p1919130896927, p1919147520649, p1919169686111⟩

private def rows1385239 : List Row :=
  [.composite 199, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 251, .composite 2, .composite 3, .composite 2, .witness 1918981284361 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1919020072367 4 2, .composite 2,
   .composite 3, .composite 2, .witness 1919031154627 10 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 1919053319399 4 2, .composite 2, .composite 3, .composite 2, .witness 1919064401783 4 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 383, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 191,
   .composite 2, .composite 3, .composite 2, .witness 1919130896927 4 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1919147520649 13 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 521, .composite 2, .witness 1919169686111 4 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 1009, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2]

private theorem checked1385239 : adjacentBlockCheck known1385239 1385239 rows1385239 = true := by decide +kernel
private theorem block1385239 (m : ℕ) (low : 1385239 ≤ m) (high : m < 1385367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385239 primes1385239 1385239 rows1385239 checked1385239 m low high prime

private def known1385367 : List ℕ := [1919247266149, 1919286056687, 1919297139761, 1919302681313, 1919313764281, 1919330389189, 1919335930793, 1919363638867, 1919413514033, 1919435680907, 1919446764293, 1919496640669, 1919529891673, 1919546517509, 1919552059417]
private theorem primes1385367 : known1385367.Forall Nat.Prime :=
  ⟨p1919247266149, p1919286056687, p1919297139761, p1919302681313, p1919313764281, p1919330389189, p1919335930793, p1919363638867, p1919413514033, p1919435680907, p1919446764293, p1919496640669, p1919529891673, p1919546517509, p1919552059417⟩

private def rows1385367 : List Row :=
  [.composite 3, .composite 2, .witness 1919247266149 5 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 1919286056687 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1919297139761 2 4, .composite 2, .witness 1919302681313 2 4, .composite 2, .composite 3,
   .composite 2, .witness 1919313764281 2 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1919330389189 5 4, .composite 2, .witness 1919335930793 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 337, .composite 2, .composite 3, .composite 2, .witness 1919363638867 10 2,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1919413514033 2 4, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1919435680907 10 4, .composite 2, .composite 3, .composite 2, .witness 1919446764293 8 7,
   .composite 2, .composite 127, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1919496640669 5 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .witness 1919529891673 2 7,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .witness 1919546517509 7 4, .composite 2, .witness 1919552059417 2 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 307,
   .composite 2, .composite 3, .composite 2]

private theorem checked1385367 : adjacentBlockCheck known1385367 1385367 rows1385367 = true := by decide +kernel
private theorem block1385367 (m : ℕ) (low : 1385367 ≤ m) (high : m < 1385495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385367 primes1385367 1385367 rows1385367 checked1385367 m low high prime

private def known1385495 : List ℕ := [1919629645429, 1919668441433, 1919779284701, 1919784826801, 1919801453737, 1919895673601, 1919912300857, 1919945555617]
private theorem primes1385495 : known1385495.Forall Nat.Prime :=
  ⟨p1919629645429, p1919668441433, p1919779284701, p1919784826801, p1919801453737, p1919895673601, p1919912300857, p1919945555617⟩

private def rows1385495 : List Row :=
  [.composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1919629645429 17 5, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .witness 1919668441433 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 173, .composite 2, .composite 3,
   .composite 2, .witness 1919779284701 7 4, .composite 2, .witness 1919784826801 2 7, .composite 2,
   .composite 3, .composite 2, .composite 859, .composite 2, .witness 1919801453737 2 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 293, .composite 2, .composite 167,
   .composite 2, .composite 3, .composite 2, .witness 1919895673601 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1919912300857 2 5,
   .composite 2, .composite 281, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 971, .composite 2, .composite 3,
   .composite 2, .witness 1919945555617 2 5, .composite 2]

private theorem checked1385495 : adjacentBlockCheck known1385495 1385495 rows1385495 = true := by decide +kernel
private theorem block1385495 (m : ℕ) (low : 1385495 ≤ m) (high : m < 1385623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385495 primes1385495 1385495 rows1385495 checked1385495 m low high prime

private def known1385623 : List ℕ := [1920017608589, 1920145090223, 1920283661861, 1920300290939]
private theorem primes1385623 : known1385623.Forall Nat.Prime :=
  ⟨p1920017608589, p1920145090223, p1920283661861, p1920300290939⟩

private def rows1385623 : List Row :=
  [.composite 271, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 419, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1920017608589 7 4,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1920145090223 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 967, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 109,
   .composite 2, .composite 113, .composite 2, .composite 3, .composite 2,
   .composite 499, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 1049, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1920283661861 8 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1920300290939 10 4, .composite 2]

private theorem checked1385623 : adjacentBlockCheck known1385623 1385623 rows1385623 = true := by decide +kernel
private theorem block1385623 (m : ℕ) (low : 1385623 ≤ m) (high : m < 1385751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385623 primes1385623 1385623 rows1385623 checked1385623 m low high prime

private def known1385751 : List ℕ := [1920311377001, 1920350178287, 1920377893727, 1920383436833, 1920444403681, 1920466584461, 1920516473833, 1920533103887, 1920544190347, 1920560820571, 1920610711309, 1920616254761, 1920632884721, 1920643972109]
private theorem primes1385751 : known1385751.Forall Nat.Prime :=
  ⟨p1920311377001, p1920350178287, p1920377893727, p1920383436833, p1920444403681, p1920466584461, p1920516473833, p1920533103887, p1920544190347, p1920560820571, p1920610711309, p1920616254761, p1920632884721, p1920643972109⟩

private def rows1385751 : List Row :=
  [.composite 3, .composite 2, .witness 1920311377001 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1920350178287 4 2, .composite 2, .composite 3, .composite 2,
   .composite 251, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 1920377893727 4 2, .composite 2, .witness 1920383436833 2 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1920444403681 2 11, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 683, .composite 2, .witness 1920466584461 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1920516473833 11 4, .composite 2, .composite 3, .composite 2,
   .composite 277, .composite 2, .witness 1920533103887 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1920544190347 10 7, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1920560820571 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1920610711309 5 4, .composite 2, .witness 1920616254761 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1920632884721 2 8, .composite 2,
   .composite 3, .composite 2, .witness 1920643972109 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1385751 : adjacentBlockCheck known1385751 1385751 rows1385751 = true := by decide +kernel
private theorem block1385751 (m : ℕ) (low : 1385751 ≤ m) (high : m < 1385879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385751 primes1385751 1385751 rows1385751 checked1385751 m low high prime

private def known1385879 : List ℕ := [1920682776767, 1920699407437, 1920716038147, 1920777018197, 1920799192979, 1920849086731, 1920865718201, 1920893437291, 1920932243543, 1920959964149]
private theorem primes1385879 : known1385879.Forall Nat.Prime :=
  ⟨p1920682776767, p1920699407437, p1920716038147, p1920777018197, p1920799192979, p1920849086731, p1920865718201, p1920893437291, p1920932243543, p1920959964149⟩

private def rows1385879 : List Row :=
  [.composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1920682776767 4 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1920699407437 5 4,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .witness 1920716038147 10 2, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 1920777018197 8 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 397, .composite 2,
   .witness 1920799192979 10 4, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 619, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1920849086731 10 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1920865718201 2 4,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 1920893437291 10 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1920932243543 16 2, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 1920959964149 7 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 811, .composite 2, .composite 257, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1385879 : adjacentBlockCheck known1385879 1385879 rows1385879 = true := by decide +kernel
private theorem block1385879 (m : ℕ) (low : 1385879 ≤ m) (high : m < 1386007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1385879 primes1385879 1385879 rows1385879 checked1385879 m low high prime

private def known1386007 : List ℕ := [1921032035729, 1921098565357, 1921115197669, 1921142918369, 1921214994239, 1921226082869, 1921242715913, 1921264892969]
private theorem primes1386007 : known1386007.Forall Nat.Prime :=
  ⟨p1921032035729, p1921098565357, p1921115197669, p1921142918369, p1921214994239, p1921226082869, p1921242715913, p1921264892969⟩

private def rows1386007 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1921032035729 2 8, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1921098565357 5 4, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 1921115197669 7 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1921142918369 2 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 211, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 757, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1921214994239 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1921226082869 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1921242715913 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1921264892969 2 8, .composite 2, .composite 3, .composite 2, .composite 409,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 311, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 7, .composite 2]

private theorem checked1386007 : adjacentBlockCheck known1386007 1386007 rows1386007 = true := by decide +kernel
private theorem block1386007 (m : ℕ) (low : 1386007 ≤ m) (high : m < 1386135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386007 primes1386007 1386007 rows1386007 checked1386007 m low high prime

private def known1386135 : List ℕ := [1921381327319, 1921409049817, 1921458951793, 1921492220033, 1921497764717, 1921531033237, 1921547667161, 1921580936467, 1921614205717, 1921658565097]
private theorem primes1386135 : known1386135.Forall Nat.Prime :=
  ⟨p1921381327319, p1921409049817, p1921458951793, p1921492220033, p1921497764717, p1921531033237, p1921547667161, p1921580936467, p1921614205717, p1921658565097⟩

private def rows1386135 : List Row :=
  [.composite 3, .composite 2, .composite 229, .composite 2, .witness 1921381327319 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1921409049817 14 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 269, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 1921458951793 11 4, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 281, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1921492220033 2 4,
   .composite 2, .witness 1921497764717 8 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .witness 1921531033237 5 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 1921547667161 2 8,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1921580936467 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 1921614205717 5 4, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1921658565097 2 5,
   .composite 2, .composite 317, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 401, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1386135 : adjacentBlockCheck known1386135 1386135 rows1386135 = true := by decide +kernel
private theorem block1386135 (m : ℕ) (low : 1386135 ≤ m) (high : m < 1386263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386135 primes1386135 1386135 rows1386135 checked1386135 m low high prime

private def known1386263 : List ℕ := [1921725105149, 1921747285429, 1921780556081, 1921808281823, 1921858188643, 1921863733967, 1921874824427, 1921930277567, 1921996821937, 1922041185959, 1922046731639, 1922057822611]
private theorem primes1386263 : known1386263.Forall Nat.Prime :=
  ⟨p1921725105149, p1921747285429, p1921780556081, p1921808281823, p1921858188643, p1921863733967, p1921874824427, p1921930277567, p1921996821937, p1922041185959, p1922046731639, p1922057822611⟩

private def rows1386263 : List Row :=
  [.witness 1921725105149 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 1051, .composite 2, .witness 1921747285429 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1921780556081 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 1921808281823 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 1921858188643 10 5, .composite 2,
   .witness 1921863733967 4 2, .composite 2, .composite 3, .composite 2, .witness 1921874824427 10 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 151, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1921930277567 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 1921996821937 14 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 1922041185959 4 7,
   .composite 2, .witness 1922046731639 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1922057822611 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 727, .composite 2]

private theorem checked1386263 : adjacentBlockCheck known1386263 1386263 rows1386263 = true := by decide +kernel
private theorem block1386263 (m : ℕ) (low : 1386263 ≤ m) (high : m < 1386391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386263 primes1386263 1386263 rows1386263 checked1386263 m low high prime

private def known1386391 : List ℕ := [1922157643559, 1922224184329, 1922263012609, 1922324017433, 1922357293057, 1922379476821]
private theorem primes1386391 : known1386391.Forall Nat.Prime :=
  ⟨p1922157643559, p1922224184329, p1922263012609, p1922324017433, p1922357293057, p1922379476821⟩

private def rows1386391 : List Row :=
  [.composite 223, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 113, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 991, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1922157643559 4 2, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 199, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 239, .composite 2,
   .composite 3, .composite 2, .witness 1922224184329 2 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1922263012609 13 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 157, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1922324017433 2 4, .composite 2,
   .composite 211, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1922357293057 2 5, .composite 2, .composite 1069, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1922379476821 7 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2]

private theorem checked1386391 : adjacentBlockCheck known1386391 1386391 rows1386391 = true := by decide +kernel
private theorem block1386391 (m : ℕ) (low : 1386391 ≤ m) (high : m < 1386519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386391 primes1386391 1386391 rows1386391 checked1386391 m low high prime

private def known1386519 : List ℕ := [1922523675581, 1922540314237, 1922573591717, 1922623508401, 1922678971777, 1922690065277, 1922706704593, 1922745530137, 1922778809447]
private theorem primes1386519 : known1386519.Forall Nat.Prime :=
  ⟨p1922523675581, p1922540314237, p1922573591717, p1922623508401, p1922678971777, p1922690065277, p1922706704593, p1922745530137, p1922778809447⟩

private def rows1386519 : List Row :=
  [.composite 3, .composite 2, .composite 647, .composite 2, .composite 467,
   .composite 2, .composite 3, .composite 2, .composite 431, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .witness 1922523675581 7 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1922540314237 5 4, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1922573591717 8 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 1922623508401 2 7, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1922678971777 13 8, .composite 2,
   .composite 3, .composite 2, .witness 1922690065277 8 5, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2, .witness 1922706704593 11 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .witness 1922745530137 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 1922778809447 4 2,
   .composite 2, .composite 3, .composite 2]

private theorem checked1386519 : adjacentBlockCheck known1386519 1386519 rows1386519 = true := by decide +kernel
private theorem block1386519 (m : ℕ) (low : 1386519 ≤ m) (high : m < 1386647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386519 primes1386519 1386519 rows1386519 checked1386519 m low high prime

private def known1386647 : List ℕ := [1922823182279, 1922845368863, 1922911929041, 1922945210183, 1923022866337, 1923028413121, 1923094977029, 1923122712211, 1923139353361]
private theorem primes1386647 : known1386647.Forall Nat.Prime :=
  ⟨p1922823182279, p1922845368863, p1922911929041, p1922945210183, p1923022866337, p1923028413121, p1923094977029, p1923122712211, p1923139353361⟩

private def rows1386647 : List Row :=
  [.composite 23, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 569, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1922823182279 4 2, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1922845368863 4 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 197, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .witness 1922911929041 2 8,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .witness 1922945210183 4 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 307, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 1061, .composite 2, .composite 3, .composite 2, .witness 1923022866337 2 5,
   .composite 2, .witness 1923028413121 2 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1923094977029 7 4, .composite 2, .composite 3, .composite 2, .composite 379,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1923122712211 10 5, .composite 2, .composite 293, .composite 2, .composite 3,
   .composite 2, .witness 1923139353361 2 7, .composite 2]

private theorem checked1386647 : adjacentBlockCheck known1386647 1386647 rows1386647 = true := by decide +kernel
private theorem block1386647 (m : ℕ) (low : 1386647 ≤ m) (high : m < 1386775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386647 primes1386647 1386647 rows1386647 checked1386647 m low high prime

private def known1386775 : List ℕ := [1923155993831, 1923178180291, 1923244749277, 1923272485819, 1923278031733, 1923322411877, 1923372338441, 1923388980767, 1923438908159, 1923444455677, 1923494383781]
private theorem primes1386775 : known1386775.Forall Nat.Prime :=
  ⟨p1923155993831, p1923178180291, p1923244749277, p1923272485819, p1923278031733, p1923322411877, p1923372338441, p1923388980767, p1923438908159, p1923444455677, p1923494383781⟩

private def rows1386775 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 1923155993831 16 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1923178180291 10 10, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 263,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 1923244749277 5 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 359, .composite 2, .composite 3,
   .composite 2, .witness 1923272485819 10 7, .composite 2, .witness 1923278031733 17 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1923322411877 8 5,
   .composite 2, .composite 863, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 1923372338441 2 4, .composite 2, .composite 1019,
   .composite 2, .composite 3, .composite 2, .witness 1923388980767 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 1923438908159 4 2, .composite 2, .witness 1923444455677 5 4, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 367, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 433,
   .composite 2, .witness 1923494383781 7 4, .composite 2]

private theorem checked1386775 : adjacentBlockCheck known1386775 1386775 rows1386775 = true := by decide +kernel
private theorem block1386775 (m : ℕ) (low : 1386775 ≤ m) (high : m < 1386903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386775 primes1386775 1386775 rows1386775 checked1386775 m low high prime

private def known1386903 : List ℕ := [1923572051039, 1923621980807, 1923627528593, 1923638624113, 1923705198517, 1923744034061, 1923788417953, 1923827254417]
private theorem primes1386903 : known1386903.Forall Nat.Prime :=
  ⟨p1923572051039, p1923621980807, p1923627528593, p1923638624113, p1923705198517, p1923744034061, p1923788417953, p1923827254417⟩

private def rows1386903 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 409, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1923572051039 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 353,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 1923621980807 4 2,
   .composite 2, .witness 1923627528593 2 4, .composite 2, .composite 3, .composite 2,
   .witness 1923638624113 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 449, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1923705198517 5 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .witness 1923744034061 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 929,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .witness 1923788417953 11 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 1923827254417 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 593,
   .composite 2, .composite 3, .composite 2]

private theorem checked1386903 : adjacentBlockCheck known1386903 1386903 rows1386903 = true := by decide +kernel
private theorem block1386903 (m : ℕ) (low : 1386903 ≤ m) (high : m < 1387031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1386903 primes1386903 1386903 rows1386903 checked1386903 m low high prime

private def known1387031 : List ℕ := [1923871639343, 1923877187513, 1923960410759, 1924071377803, 1924093571627, 1924104668257, 1924110209209, 1924126862633, 1924176799547, 1924187896739]
private theorem primes1387031 : known1387031.Forall Nat.Prime :=
  ⟨p1923871639343, p1923877187513, p1923960410759, p1924071377803, p1924093571627, p1924104668257, p1924110209209, p1924126862633, p1924176799547, p1924187896739⟩

private def rows1387031 : List Row :=
  [.composite 59, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 1923871639343 4 5, .composite 2, .witness 1923877187513 2 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 233, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 1923960410759 4 2, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 193, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 751, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 739, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1924071377803 10 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1924093571627 10 4, .composite 2, .composite 3, .composite 2,
   .witness 1924104668257 14 4, .composite 2, .witness 1924110209209 2 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1924126862633 2 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1924176799547 10 4, .composite 2, .composite 3, .composite 2,
   .witness 1924187896739 10 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2]

private theorem checked1387031 : adjacentBlockCheck known1387031 1387031 rows1387031 = true := by decide +kernel
private theorem block1387031 (m : ℕ) (low : 1387031 ≤ m) (high : m < 1387159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387031 primes1387031 1387031 rows1387031 checked1387031 m low high prime

private def known1387159 : List ℕ := [1924221188567, 1924293321281, 1924343260661, 1924359907273, 1924409847317, 1924487533061, 1924493082097, 1924520827253]
private theorem primes1387159 : known1387159.Forall Nat.Prime :=
  ⟨p1924221188567, p1924293321281, p1924343260661, p1924359907273, p1924409847317, p1924487533061, p1924493082097, p1924520827253⟩

private def rows1387159 : List Row :=
  [.composite 131, .composite 2, .composite 3, .composite 2, .witness 1924221188567 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 743, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 373, .composite 2,
   .witness 1924293321281 2 8, .composite 2, .composite 3, .composite 2, .composite 883,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1924343260661 8 7, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1924359907273 11 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 199, .composite 2, .witness 1924409847317 8 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 151, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 271, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1924487533061 7 4, .composite 2, .witness 1924493082097 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1924520827253 8 7, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 251, .composite 2,
   .composite 701, .composite 2, .composite 3, .composite 2, .composite 223,
   .composite 2, .composite 5, .composite 2]

private theorem checked1387159 : adjacentBlockCheck known1387159 1387159 rows1387159 = true := by decide +kernel
private theorem block1387159 (m : ℕ) (low : 1387159 ≤ m) (high : m < 1387287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387159 primes1387159 1387159 rows1387159 checked1387159 m low high prime

private def known1387287 : List ℕ := [1924570769351, 1924637359153, 1924676204833, 1924737247723, 1924759445429, 1924776093749, 1924787192681, 1924887084389]
private theorem primes1387287 : known1387287.Forall Nat.Prime :=
  ⟨p1924570769351, p1924637359153, p1924676204833, p1924737247723, p1924759445429, p1924776093749, p1924787192681, p1924887084389⟩

private def rows1387287 : List Row :=
  [.composite 3, .composite 2, .witness 1924570769351 4 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 281, .composite 2, .composite 3, .composite 2, .composite 113,
   .composite 2, .composite 761, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1924637359153 14 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1924676204833 11 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 307, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1924737247723 10 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1924759445429 7 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .witness 1924776093749 7 4, .composite 2, .composite 3, .composite 2,
   .witness 1924787192681 2 4, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 97,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1924887084389 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 157, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2]

private theorem checked1387287 : adjacentBlockCheck known1387287 1387287 rows1387287 = true := by decide +kernel
private theorem block1387287 (m : ℕ) (low : 1387287 ≤ m) (high : m < 1387415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387287 primes1387287 1387287 rows1387287 checked1387287 m low high prime

private def known1387415 : List ℕ := [1924925931881, 1924953680149, 1924970329411, 1925153474939, 1925159024989, 1925203425263, 1925242275959]
private theorem primes1387415 : known1387415.Forall Nat.Prime :=
  ⟨p1924925931881, p1924953680149, p1924970329411, p1925153474939, p1925159024989, p1925203425263, p1925242275959⟩

private def rows1387415 : List Row :=
  [.composite 5, .composite 2, .witness 1924925931881 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 521, .composite 2,
   .composite 3, .composite 2, .witness 1924953680149 7 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 1924970329411 10 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 661,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 911, .composite 2,
   .composite 3, .composite 2, .composite 467, .composite 2, .composite 1163,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 197, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 857, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 277, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1925153474939 10 4,
   .composite 2, .witness 1925159024989 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 1925203425263 4 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1925242275959 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 1129, .composite 2]

private theorem checked1387415 : adjacentBlockCheck known1387415 1387415 rows1387415 = true := by decide +kernel
private theorem block1387415 (m : ℕ) (low : 1387415 ≤ m) (high : m < 1387543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387415 primes1387415 1387415 rows1387415 checked1387415 m low high prime

private def known1387543 : List ℕ := [1925353280017, 1925375481163, 1925386581827, 1925425434397, 1925436532157, 1925569747177, 1925619702887, 1925625253549]
private theorem primes1387543 : known1387543.Forall Nat.Prime :=
  ⟨p1925353280017, p1925375481163, p1925386581827, p1925425434397, p1925436532157, p1925569747177, p1925619702887, p1925625253549⟩

private def rows1387543 : List Row :=
  [.composite 257, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 971, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 1925353280017 2 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 797,
   .composite 2, .witness 1925375481163 10 5, .composite 2, .composite 3, .composite 2,
   .witness 1925386581827 10 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1925425434397 5 4,
   .composite 2, .composite 3, .composite 2, .witness 1925436532157 8 10, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 383, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 353, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1925569747177 2 5, .composite 2, .composite 227, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 479, .composite 2, .composite 3, .composite 2, .witness 1925619702887 4 2,
   .composite 2, .witness 1925625253549 5 4, .composite 2]

private theorem checked1387543 : adjacentBlockCheck known1387543 1387543 rows1387543 = true := by decide +kernel
private theorem block1387543 (m : ℕ) (low : 1387543 ≤ m) (high : m < 1387671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387543 primes1387543 1387543 rows1387543 checked1387543 m low high prime

private def known1387671 : List ℕ := [1925658557717, 1925686311473, 1925758471849, 1925769573797, 1925802879269, 1925936103899, 1925941654993]
private theorem primes1387671 : known1387671.Forall Nat.Prime :=
  ⟨p1925658557717, p1925686311473, p1925758471849, p1925769573797, p1925802879269, p1925936103899, p1925941654993⟩

private def rows1387671 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .witness 1925658557717 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1925686311473 2 4, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 937, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 601, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1925758471849 13 4, .composite 2, .composite 3, .composite 2,
   .witness 1925769573797 8 5, .composite 2, .composite 157, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1925802879269 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 211, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 113, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 1925936103899 10 4, .composite 2, .witness 1925941654993 11 4, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1387671 : adjacentBlockCheck known1387671 1387671 rows1387671 = true := by decide +kernel
private theorem block1387671 (m : ℕ) (low : 1387671 ≤ m) (high : m < 1387799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387671 primes1387671 1387671 rows1387671 checked1387671 m low high prime

private def known1387799 : List ℕ := [1925991615593, 1926008269247, 1926041576573, 1926052679267, 1926119295229, 1926124846777, 1926185912617, 1926202566941, 1926208118621, 1926302495401, 1926324702221]
private theorem primes1387799 : known1387799.Forall Nat.Prime :=
  ⟨p1925991615593, p1926008269247, p1926041576573, p1926052679267, p1926119295229, p1926124846777, p1926185912617, p1926202566941, p1926208118621, p1926302495401, p1926324702221⟩

private def rows1387799 : List Row :=
  [.composite 7, .composite 2, .witness 1925991615593 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1926008269247 4 2, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 1926041576573 8 7, .composite 2, .composite 3, .composite 2, .witness 1926052679267 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 853, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 1926119295229 7 7, .composite 2,
   .witness 1926124846777 2 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 401, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 1926185912617 2 5, .composite 2, .composite 239,
   .composite 2, .composite 3, .composite 2, .witness 1926202566941 8 7, .composite 2,
   .witness 1926208118621 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 457, .composite 2, .composite 3, .composite 2, .witness 1926302495401 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1926324702221 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1387799 : adjacentBlockCheck known1387799 1387799 rows1387799 = true := by decide +kernel
private theorem block1387799 (m : ℕ) (low : 1387799 ≤ m) (high : m < 1387927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387799 primes1387799 1387799 rows1387799 checked1387799 m low high prime

private def known1387927 : List ℕ := [1926341357309, 1926385771223, 1926435737081, 1926507912107, 1926552273719, 1926574536101, 1926602296379, 1926624504671, 1926657817661, 1926691130801]
private theorem primes1387927 : known1387927.Forall Nat.Prime :=
  ⟨p1926341357309, p1926385771223, p1926435737081, p1926507912107, p1926552273719, p1926574536101, p1926602296379, p1926624504671, p1926657817661, p1926691130801⟩

private def rows1387927 : List Row :=
  [.witness 1926341357309 7 4, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 167, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1926385771223 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .witness 1926435737081 2 8,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1926507912107 10 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 311, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 1926552273719 4 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1926574536101 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .witness 1926602296379 10 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 1926624504671 4 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .witness 1926657817661 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 277, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1926691130801 2 4, .composite 2]

private theorem checked1387927 : adjacentBlockCheck known1387927 1387927 rows1387927 = true := by decide +kernel
private theorem block1387927 (m : ℕ) (low : 1387927 ≤ m) (high : m < 1388055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1387927 primes1387927 1387927 rows1387927 checked1387927 m low high prime

private def known1388055 : List ℕ := [1926707787461, 1926718891781, 1926735547141, 1926757757921, 1926768862549, 1926857700749, 1926868805681, 1926935435429, 1926990961843, 1927018725197]
private theorem primes1388055 : known1388055.Forall Nat.Prime :=
  ⟨p1926707787461, p1926718891781, p1926735547141, p1926757757921, p1926768862549, p1926857700749, p1926868805681, p1926935435429, p1926990961843, p1927018725197⟩

private def rows1388055 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .witness 1926707787461 7 4,
   .composite 2, .composite 3, .composite 2, .witness 1926718891781 8 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1926735547141 17 5,
   .composite 2, .composite 461, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1926757757921 2 4, .composite 2, .composite 3,
   .composite 2, .witness 1926768862549 5 4, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 1087,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .witness 1926857700749 7 4, .composite 2,
   .composite 3, .composite 2, .witness 1926868805681 2 4, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 1926935435429 7 8, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 419, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .witness 1926990961843 10 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1927018725197 8 5, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1388055 : adjacentBlockCheck known1388055 1388055 rows1388055 = true := by decide +kernel
private theorem block1388055 (m : ℕ) (low : 1388055 ≤ m) (high : m < 1388183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1388055 primes1388055 1388055 rows1388055 checked1388055 m low high prime

private def known1388183 : List ℕ := [1927052041469, 1927174203527, 1927218627029, 1927290816359, 1927318581833, 1927340794349, 1927357453837, 1927368560197]
private theorem primes1388183 : known1388183.Forall Nat.Prime :=
  ⟨p1927052041469, p1927174203527, p1927218627029, p1927290816359, p1927318581833, p1927340794349, p1927357453837, p1927368560197⟩

private def rows1388183 : List Row :=
  [.witness 1927052041469 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 131,
   .composite 2, .composite 607, .composite 2, .composite 3, .composite 2,
   .composite 593, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1927174203527 4 2,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .witness 1927218627029 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 193, .composite 2, .composite 431, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .witness 1927290816359 4 2, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1927318581833 2 4, .composite 2, .composite 251, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1927340794349 7 4,
   .composite 2, .composite 3, .composite 2, .composite 877, .composite 2,
   .witness 1927357453837 5 4, .composite 2, .composite 3, .composite 2, .witness 1927368560197 5 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1388183 : adjacentBlockCheck known1388183 1388183 rows1388183 = true := by decide +kernel
private theorem block1388183 (m : ℕ) (low : 1388183 ≤ m) (high : m < 1388311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1388183 primes1388183 1388183 rows1388183 checked1388183 m low high prime

private def known1388311 : List ℕ := [1927440752267, 1927451857333, 1927524052439, 1927535159371, 1927551819707, 1927568480107, 1927601801137, 1927635122279, 1927685104913, 1927707319541]
private theorem primes1388311 : known1388311.Forall Nat.Prime :=
  ⟨p1927440752267, p1927451857333, p1927524052439, p1927535159371, p1927551819707, p1927568480107, p1927601801137, p1927635122279, p1927685104913, p1927707319541⟩

private def rows1388311 : List Row :=
  [.composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 1927440752267 10 4, .composite 2, .composite 3,
   .composite 2, .witness 1927451857333 17 2, .composite 2, .composite 59, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 347, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 1927524052439 4 7, .composite 2, .composite 3,
   .composite 2, .witness 1927535159371 10 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1927551819707 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1927568480107 10 2, .composite 2,
   .composite 1051, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 263, .composite 2, .composite 3, .composite 2,
   .witness 1927601801137 2 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 719, .composite 2,
   .composite 3, .composite 2, .witness 1927635122279 4 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 673, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 1927685104913 2 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 619, .composite 2, .witness 1927707319541 7 4, .composite 2,
   .composite 3, .composite 2, .composite 199, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 487, .composite 2]

private theorem checked1388311 : adjacentBlockCheck known1388311 1388311 rows1388311 = true := by decide +kernel
private theorem block1388311 (m : ℕ) (low : 1388311 ≤ m) (high : m < 1388439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1388311 primes1388311 1388311 rows1388311 checked1388311 m low high prime

private def known1388439 : List ℕ := [1927790625599, 1927823948513, 1927840609649, 1927857271541, 1927868379527, 1927873932997, 1927885041287]
private theorem primes1388439 : known1388439.Forall Nat.Prime :=
  ⟨p1927790625599, p1927823948513, p1927840609649, p1927857271541, p1927868379527, p1927873932997, p1927885041287⟩

private def rows1388439 : List Row :=
  [.composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .witness 1927790625599 4 2, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .witness 1927823948513 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1927840609649 2 8, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1927857271541 8 7,
   .composite 2, .composite 3, .composite 2, .witness 1927868379527 4 2, .composite 2,
   .witness 1927873932997 5 8, .composite 2, .composite 3, .composite 2, .witness 1927885041287 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 179,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 149, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 463, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 109, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 439, .composite 2,
   .composite 3, .composite 2, .composite 307, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1388439 : adjacentBlockCheck known1388439 1388439 rows1388439 = true := by decide +kernel
private theorem block1388439 (m : ℕ) (low : 1388439 ≤ m) (high : m < 1388567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1388439 primes1388439 1388439 rows1388439 checked1388439 m low high prime

theorem group1384471 (m : ℕ) (low : 1384471 ≤ m) (high : m < 1388567)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1386519 : m < 1386519
  ·
    by_cases h1385495 : m < 1385495
    ·
      by_cases h1384983 : m < 1384983
      ·
        by_cases h1384727 : m < 1384727
        ·
          by_cases h1384599 : m < 1384599
          ·
            exact block1384471 m low h1384599 prime
          ·
            exact block1384599 m (Nat.le_of_not_gt h1384599) h1384727 prime
        ·
          by_cases h1384855 : m < 1384855
          ·
            exact block1384727 m (Nat.le_of_not_gt h1384727) h1384855 prime
          ·
            exact block1384855 m (Nat.le_of_not_gt h1384855) h1384983 prime
      ·
        by_cases h1385239 : m < 1385239
        ·
          by_cases h1385111 : m < 1385111
          ·
            exact block1384983 m (Nat.le_of_not_gt h1384983) h1385111 prime
          ·
            exact block1385111 m (Nat.le_of_not_gt h1385111) h1385239 prime
        ·
          by_cases h1385367 : m < 1385367
          ·
            exact block1385239 m (Nat.le_of_not_gt h1385239) h1385367 prime
          ·
            exact block1385367 m (Nat.le_of_not_gt h1385367) h1385495 prime
    ·
      by_cases h1386007 : m < 1386007
      ·
        by_cases h1385751 : m < 1385751
        ·
          by_cases h1385623 : m < 1385623
          ·
            exact block1385495 m (Nat.le_of_not_gt h1385495) h1385623 prime
          ·
            exact block1385623 m (Nat.le_of_not_gt h1385623) h1385751 prime
        ·
          by_cases h1385879 : m < 1385879
          ·
            exact block1385751 m (Nat.le_of_not_gt h1385751) h1385879 prime
          ·
            exact block1385879 m (Nat.le_of_not_gt h1385879) h1386007 prime
      ·
        by_cases h1386263 : m < 1386263
        ·
          by_cases h1386135 : m < 1386135
          ·
            exact block1386007 m (Nat.le_of_not_gt h1386007) h1386135 prime
          ·
            exact block1386135 m (Nat.le_of_not_gt h1386135) h1386263 prime
        ·
          by_cases h1386391 : m < 1386391
          ·
            exact block1386263 m (Nat.le_of_not_gt h1386263) h1386391 prime
          ·
            exact block1386391 m (Nat.le_of_not_gt h1386391) h1386519 prime
  ·
    by_cases h1387543 : m < 1387543
    ·
      by_cases h1387031 : m < 1387031
      ·
        by_cases h1386775 : m < 1386775
        ·
          by_cases h1386647 : m < 1386647
          ·
            exact block1386519 m (Nat.le_of_not_gt h1386519) h1386647 prime
          ·
            exact block1386647 m (Nat.le_of_not_gt h1386647) h1386775 prime
        ·
          by_cases h1386903 : m < 1386903
          ·
            exact block1386775 m (Nat.le_of_not_gt h1386775) h1386903 prime
          ·
            exact block1386903 m (Nat.le_of_not_gt h1386903) h1387031 prime
      ·
        by_cases h1387287 : m < 1387287
        ·
          by_cases h1387159 : m < 1387159
          ·
            exact block1387031 m (Nat.le_of_not_gt h1387031) h1387159 prime
          ·
            exact block1387159 m (Nat.le_of_not_gt h1387159) h1387287 prime
        ·
          by_cases h1387415 : m < 1387415
          ·
            exact block1387287 m (Nat.le_of_not_gt h1387287) h1387415 prime
          ·
            exact block1387415 m (Nat.le_of_not_gt h1387415) h1387543 prime
    ·
      by_cases h1388055 : m < 1388055
      ·
        by_cases h1387799 : m < 1387799
        ·
          by_cases h1387671 : m < 1387671
          ·
            exact block1387543 m (Nat.le_of_not_gt h1387543) h1387671 prime
          ·
            exact block1387671 m (Nat.le_of_not_gt h1387671) h1387799 prime
        ·
          by_cases h1387927 : m < 1387927
          ·
            exact block1387799 m (Nat.le_of_not_gt h1387799) h1387927 prime
          ·
            exact block1387927 m (Nat.le_of_not_gt h1387927) h1388055 prime
      ·
        by_cases h1388311 : m < 1388311
        ·
          by_cases h1388183 : m < 1388183
          ·
            exact block1388055 m (Nat.le_of_not_gt h1388055) h1388183 prime
          ·
            exact block1388183 m (Nat.le_of_not_gt h1388183) h1388311 prime
        ·
          by_cases h1388439 : m < 1388439
          ·
            exact block1388311 m (Nat.le_of_not_gt h1388311) h1388439 prime
          ·
            exact block1388439 m (Nat.le_of_not_gt h1388439) high prime


end AdjacentData
end SunA154258.SquareCertificate
