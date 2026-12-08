prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd

/-! Recursive Lucas certificates for the base-nine covering rows. Each listed prime
factor of `n - 1` has its own certificate later in the table. -/
namespace SunBaseNinePratt

structure Entry where
  n : Nat
  witness : Nat
  factors : List (Nat × Nat)

/-- Repeated squaring with a total fallback once the fuel runs out. -/
def modPow : Nat → Nat → Nat → Nat → Nat
  | 0, a, e, m => a^e % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then modPow fuel (a*a%m) (e/2) m
      else a * modPow fuel (a*a%m) (e/2) m % m

def checks (e : Entry) (tail : List Entry) : Bool :=
  e.n == 2 || (decide (1 < e.n) && e.n.gcd e.witness == 1 &&
    (e.factors.map (fun f => f.1 ^ f.2)).prod == e.n - 1 &&
    modPow 96 e.witness (e.n - 1) e.n == 1 &&
    e.factors.all (fun f => e.n.gcd (modPow 96 e.witness ((e.n - 1) / f.1) e.n + e.n - 1) == 1 &&
      tail.any (fun prev => prev.n == f.1)))

def verified : List Entry → Bool
  | [] => true
  | e :: tail => checks e tail && verified tail

private def prefixChecks : List Entry → List Entry → Bool
  | [], _ => true
  | e :: more, later => checks e (more ++ later) && prefixChecks more later

private theorem append_verified (front later : List Entry)
    (h : prefixChecks front later = true) (done_ : verified later = true) :
    verified (front ++ later) = true := by
  induction front with
  | nil => exact done_
  | cons e tail ih =>
    obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨he, ih ht⟩

private def nodes0 : List Entry := []
private theorem valid0 : verified nodes0 = true := rfl

private def group1 : List Entry := [
  ⟨7, 3, [(2, 1), (3, 1)]⟩,
  ⟨5, 2, [(2, 2)]⟩,
  ⟨3, 2, [(2, 1)]⟩,
  ⟨2, 1, []⟩]
private def nodes1 := group1 ++ nodes0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid1 : verified nodes1 = true :=
  append_verified group1 nodes0 (by decide +kernel) valid0

private def group2 : List Entry := [
  ⟨19, 2, [(2, 1), (3, 2)]⟩,
  ⟨17, 3, [(2, 4)]⟩,
  ⟨13, 2, [(2, 2), (3, 1)]⟩,
  ⟨11, 2, [(2, 1), (5, 1)]⟩]
private def nodes2 := group2 ++ nodes1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid2 : verified nodes2 = true :=
  append_verified group2 nodes1 (by decide +kernel) valid1

private def group3 : List Entry := [
  ⟨37, 2, [(2, 2), (3, 2)]⟩,
  ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
  ⟨29, 2, [(2, 2), (7, 1)]⟩,
  ⟨23, 5, [(2, 1), (11, 1)]⟩]
private def nodes3 := group3 ++ nodes2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid3 : verified nodes3 = true :=
  append_verified group3 nodes2 (by decide +kernel) valid2

private def group4 : List Entry := [
  ⟨53, 2, [(2, 2), (13, 1)]⟩,
  ⟨47, 5, [(2, 1), (23, 1)]⟩,
  ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩,
  ⟨41, 6, [(2, 3), (5, 1)]⟩]
private def nodes4 := group4 ++ nodes3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid4 : verified nodes4 = true :=
  append_verified group4 nodes3 (by decide +kernel) valid3

private def group5 : List Entry := [
  ⟨73, 5, [(2, 3), (3, 2)]⟩,
  ⟨71, 7, [(2, 1), (5, 1), (7, 1)]⟩,
  ⟨61, 2, [(2, 2), (3, 1), (5, 1)]⟩,
  ⟨59, 2, [(2, 1), (29, 1)]⟩]
private def nodes5 := group5 ++ nodes4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid5 : verified nodes5 = true :=
  append_verified group5 nodes4 (by decide +kernel) valid4

private def group6 : List Entry := [
  ⟨107, 2, [(2, 1), (53, 1)]⟩,
  ⟨101, 2, [(2, 2), (5, 2)]⟩,
  ⟨89, 3, [(2, 3), (11, 1)]⟩,
  ⟨83, 2, [(2, 1), (41, 1)]⟩]
private def nodes6 := group6 ++ nodes5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid6 : verified nodes6 = true :=
  append_verified group6 nodes5 (by decide +kernel) valid5

private def group7 : List Entry := [
  ⟨137, 3, [(2, 3), (17, 1)]⟩,
  ⟨131, 2, [(2, 1), (5, 1), (13, 1)]⟩,
  ⟨127, 3, [(2, 1), (3, 2), (7, 1)]⟩,
  ⟨113, 3, [(2, 4), (7, 1)]⟩]
private def nodes7 := group7 ++ nodes6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid7 : verified nodes7 = true :=
  append_verified group7 nodes6 (by decide +kernel) valid6

private def group8 : List Entry := [
  ⟨181, 2, [(2, 2), (3, 2), (5, 1)]⟩,
  ⟨179, 2, [(2, 1), (89, 1)]⟩,
  ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
  ⟨139, 2, [(2, 1), (3, 1), (23, 1)]⟩]
private def nodes8 := group8 ++ nodes7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid8 : verified nodes8 = true :=
  append_verified group8 nodes7 (by decide +kernel) valid7

private def group9 : List Entry := [
  ⟨263, 5, [(2, 1), (131, 1)]⟩,
  ⟨241, 7, [(2, 4), (3, 1), (5, 1)]⟩,
  ⟨227, 2, [(2, 1), (113, 1)]⟩,
  ⟨211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]⟩]
private def nodes9 := group9 ++ nodes8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid9 : verified nodes9 = true :=
  append_verified group9 nodes8 (by decide +kernel) valid8

private def group10 : List Entry := [
  ⟨331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]⟩,
  ⟨313, 10, [(2, 3), (3, 1), (13, 1)]⟩,
  ⟨307, 5, [(2, 1), (3, 2), (17, 1)]⟩,
  ⟨271, 6, [(2, 1), (3, 3), (5, 1)]⟩]
private def nodes10 := group10 ++ nodes9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid10 : verified nodes10 = true :=
  append_verified group10 nodes9 (by decide +kernel) valid9

private def group11 : List Entry := [
  ⟨491, 2, [(2, 1), (5, 1), (7, 2)]⟩,
  ⟨397, 5, [(2, 2), (3, 2), (11, 1)]⟩,
  ⟨379, 2, [(2, 1), (3, 3), (7, 1)]⟩,
  ⟨367, 6, [(2, 1), (3, 1), (61, 1)]⟩]
private def nodes11 := group11 ++ nodes10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid11 : verified nodes11 = true :=
  append_verified group11 nodes10 (by decide +kernel) valid10

private def group12 : List Entry := [
  ⟨733, 6, [(2, 2), (3, 1), (61, 1)]⟩,
  ⟨641, 3, [(2, 7), (5, 1)]⟩,
  ⟨631, 3, [(2, 1), (3, 2), (5, 1), (7, 1)]⟩,
  ⟨521, 3, [(2, 3), (5, 1), (13, 1)]⟩]
private def nodes12 := group12 ++ nodes11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid12 : verified nodes12 = true :=
  append_verified group12 nodes11 (by decide +kernel) valid11

private def group13 : List Entry := [
  ⟨1217, 3, [(2, 6), (19, 1)]⟩,
  ⟨1201, 11, [(2, 4), (3, 1), (5, 2)]⟩,
  ⟨1051, 7, [(2, 1), (3, 1), (5, 2), (7, 1)]⟩,
  ⟨883, 2, [(2, 1), (3, 2), (7, 2)]⟩]
private def nodes13 := group13 ++ nodes12
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid13 : verified nodes13 = true :=
  append_verified group13 nodes12 (by decide +kernel) valid12

private def group14 : List Entry := [
  ⟨2551, 6, [(2, 1), (3, 1), (5, 2), (17, 1)]⟩,
  ⟨2017, 5, [(2, 5), (3, 2), (7, 1)]⟩,
  ⟨1447, 3, [(2, 1), (3, 1), (241, 1)]⟩,
  ⟨1277, 2, [(2, 2), (11, 1), (29, 1)]⟩]
private def nodes14 := group14 ++ nodes13
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid14 : verified nodes14 = true :=
  append_verified group14 nodes13 (by decide +kernel) valid13

private def group15 : List Entry := [
  ⟨4297, 5, [(2, 3), (3, 1), (179, 1)]⟩,
  ⟨4111, 12, [(2, 1), (3, 1), (5, 1), (137, 1)]⟩,
  ⟨3911, 13, [(2, 1), (5, 1), (17, 1), (23, 1)]⟩,
  ⟨3511, 7, [(2, 1), (3, 3), (5, 1), (13, 1)]⟩]
private def nodes15 := group15 ++ nodes14
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid15 : verified nodes15 = true :=
  append_verified group15 nodes14 (by decide +kernel) valid14

private def group16 : List Entry := [
  ⟨5351, 11, [(2, 1), (5, 2), (107, 1)]⟩,
  ⟨4903, 3, [(2, 1), (3, 1), (19, 1), (43, 1)]⟩,
  ⟨4591, 11, [(2, 1), (3, 3), (5, 1), (17, 1)]⟩,
  ⟨4561, 11, [(2, 4), (3, 1), (5, 1), (19, 1)]⟩]
private def nodes16 := group16 ++ nodes15
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid16 : verified nodes16 = true :=
  append_verified group16 nodes15 (by decide +kernel) valid15

private def group17 : List Entry := [
  ⟨8951, 13, [(2, 1), (5, 2), (179, 1)]⟩,
  ⟨8069, 2, [(2, 2), (2017, 1)]⟩,
  ⟨7823, 5, [(2, 1), (3911, 1)]⟩,
  ⟨7549, 2, [(2, 2), (3, 1), (17, 1), (37, 1)]⟩]
private def nodes17 := group17 ++ nodes16
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid17 : verified nodes17 = true :=
  append_verified group17 nodes16 (by decide +kernel) valid16

private def group18 : List Entry := [
  ⟨19927, 6, [(2, 1), (3, 5), (41, 1)]⟩,
  ⟨19141, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]⟩,
  ⟨16673, 3, [(2, 5), (521, 1)]⟩,
  ⟨12479, 23, [(2, 1), (17, 1), (367, 1)]⟩]
private def nodes18 := group18 ++ nodes17
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid18 : verified nodes18 = true :=
  append_verified group18 nodes17 (by decide +kernel) valid17

private def group19 : List Entry := [
  ⟨28351, 6, [(2, 1), (3, 4), (5, 2), (7, 1)]⟩,
  ⟨26251, 2, [(2, 1), (3, 1), (5, 4), (7, 1)]⟩,
  ⟨24151, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (23, 1)]⟩,
  ⟨21433, 5, [(2, 3), (3, 1), (19, 1), (47, 1)]⟩]
private def nodes19 := group19 ++ nodes18
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid19 : verified nodes19 = true :=
  append_verified group19 nodes18 (by decide +kernel) valid18

private def group20 : List Entry := [
  ⟨110251, 7, [(2, 1), (3, 2), (5, 3), (7, 2)]⟩,
  ⟨78877, 2, [(2, 2), (3, 2), (7, 1), (313, 1)]⟩,
  ⟨64553, 3, [(2, 3), (8069, 1)]⟩,
  ⟨33751, 6, [(2, 1), (3, 3), (5, 4)]⟩]
private def nodes20 := group20 ++ nodes19
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid20 : verified nodes20 = true :=
  append_verified group20 nodes19 (by decide +kernel) valid19

private def group21 : List Entry := [
  ⟨391151, 13, [(2, 1), (5, 2), (7823, 1)]⟩,
  ⟨387631, 6, [(2, 1), (3, 2), (5, 1), (59, 1), (73, 1)]⟩,
  ⟨310273, 5, [(2, 10), (3, 1), (101, 1)]⟩,
  ⟨176509, 10, [(2, 2), (3, 2), (4903, 1)]⟩]
private def nodes21 := group21 ++ nodes20
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid21 : verified nodes21 = true :=
  append_verified group21 nodes20 (by decide +kernel) valid20

private def group22 : List Entry := [
  ⟨3369031, 12, [(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (263, 1)]⟩,
  ⟨1179383, 5, [(2, 1), (491, 1), (1201, 1)]⟩,
  ⟨755551, 11, [(2, 1), (3, 2), (5, 2), (23, 1), (73, 1)]⟩,
  ⟨487891, 2, [(2, 1), (3, 3), (5, 1), (13, 1), (139, 1)]⟩]
private def nodes22 := group22 ++ nodes21
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid22 : verified nodes22 = true :=
  append_verified group22 nodes21 (by decide +kernel) valid21

private def group23 : List Entry := [
  ⟨22996651, 2, [(2, 1), (3, 1), (5, 2), (19, 1), (8069, 1)]⟩,
  ⟨16985251, 2, [(2, 1), (3, 2), (5, 3), (7549, 1)]⟩,
  ⟨15105403, 2, [(2, 1), (3, 2), (13, 1), (64553, 1)]⟩,
  ⟨12571651, 15, [(2, 1), (3, 2), (5, 2), (7, 1), (13, 1), (307, 1)]⟩]
private def nodes23 := group23 ++ nodes22
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid23 : verified nodes23 = true :=
  append_verified group23 nodes22 (by decide +kernel) valid22

private def group24 : List Entry := [
  ⟨697381651, 7, [(2, 1), (3, 4), (5, 2), (7, 1), (17, 1), (1447, 1)]⟩,
  ⟨166148551, 14, [(2, 1), (3, 3), (5, 2), (23, 1), (5351, 1)]⟩,
  ⟨86548771, 2, [(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (23, 1), (181, 1)]⟩,
  ⟨70755931, 2, [(2, 1), (3, 4), (5, 1), (7, 1), (12479, 1)]⟩]
private def nodes24 := group24 ++ nodes23
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid24 : verified nodes24 = true :=
  append_verified group24 nodes23 (by decide +kernel) valid23

private def group25 : List Entry := [
  ⟨49229886361, 7, [(2, 3), (3, 1), (5, 1), (19141, 1), (21433, 1)]⟩,
  ⟨3020817929, 3, [(2, 3), (1217, 1), (310273, 1)]⟩,
  ⟨2664097031, 7, [(2, 1), (5, 1), (7, 1), (17, 1), (521, 1), (4297, 1)]⟩,
  ⟨1988005951, 6, [(2, 1), (3, 3), (5, 2), (7, 2), (41, 1), (733, 1)]⟩]
private def nodes25 := group25 ++ nodes24
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid25 : verified nodes25 = true :=
  append_verified group25 nodes24 (by decide +kernel) valid24

private def group26 : List Entry := [
  ⟨31278667359683, 2, [(2, 1), (227, 1), (4561, 1), (15105403, 1)]⟩,
  ⟨28546729429051, 2, [(2, 1), (3, 3), (5, 2), (7, 1), (3020817929, 1)]⟩,
  ⟨17297447591971, 2, [(2, 1), (3, 3), (5, 1), (7, 2), (13, 1), (59, 1), (89, 1), (107, 1), (179, 1)]⟩,
  ⟨2336690038259, 2, [(2, 1), (397, 1), (16673, 1), (176509, 1)]⟩]
private def nodes26 := group26 ++ nodes25
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid26 : verified nodes26 = true :=
  append_verified group26 nodes25 (by decide +kernel) valid25

private def group27 : List Entry := [
  ⟨4260648635770037050051, 10, [(2, 1), (3, 1), (5, 2), (7, 1), (4057760605495273381, 1)]⟩,
  ⟨4057760605495273381, 2, [(2, 2), (3, 2), (5, 1), (11, 1), (331, 1), (1277, 1), (4111, 1), (1179383, 1)]⟩,
  ⟨47317973274744751, 13, [(2, 1), (3, 4), (5, 3), (2336690038259, 1)]⟩,
  ⟨1430128198787051, 2, [(2, 1), (5, 2), (7, 1), (83, 1), (49229886361, 1)]⟩]
private def nodes27 := group27 ++ nodes26
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid27 : verified nodes27 = true :=
  append_verified group27 nodes26 (by decide +kernel) valid26

private def group28 : List Entry := [
  ⟨18265797539870818825168051, 2, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (641, 1), (78877, 1), (31278667359683, 1)]⟩]
private def nodes28 := group28 ++ nodes27
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem valid28 : verified nodes28 = true :=
  append_verified group28 nodes27 (by decide +kernel) valid27

def entries : List Entry := nodes28

theorem entries_verified : verified entries = true := valid28

end SunBaseNinePratt

#print axioms SunBaseNinePratt.entries_verified
