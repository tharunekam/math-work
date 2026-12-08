import Repeated41TailPrattData

namespace Repeated41Tail1523
open Repeated41TailPratt Repeated41TailPrattData Repeated41TailRows

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

/-- Explicit seed divisors and successor chains for the small-exponent sieve. -/
private def rows0 : List (Nat × List Nat) := [
  (11,[397]),
  (13,[53]),
  (17,[137]),
  (19,[229]),
  (23,[277]),
  (31,[5581]),
  (37,[149]),
  (41,[10169]),
  (43,[173]),
  (47,[3761]),
  (59,[1181]),
  (61,[733]),
  (67,[269]),
  (71,[569]),
  (73,[293])]

private theorem checked0 : rows0.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows1 : List (Nat × List Nat) := [
  (79,[317]),
  (83,[997]),
  (89,[1069]),
  (97,[389]),
  (101,[809]),
  (103,[41201, 109]),
  (107,[857]),
  (109,[5669]),
  (113,[58309, 17]),
  (127,[509]),
  (131,[269665073, 2140199, 29]),
  (137,[189061, 94531, 23633, 101]),
  (139,[557]),
  (149,[1789]),
  (163,[653])]

private theorem checked1 : rows1.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows2 : List (Nat × List Nat) := [
  (179,[31815461, 19]),
  (181,[9413]),
  (191,[3821]),
  (193,[773]),
  (197,[4729]),
  (199,[797]),
  (211,[95110361, 587101, 373]),
  (223,[11597]),
  (227,[5449]),
  (229,[2749]),
  (233,[3108221, 37]),
  (241,[3533694129556768659166595001485837028996511802181406170435598282024550401, 577]),
  (251,[5021]),
  (257,[28564009, 71]),
  (263,[119929, 67])]

private theorem checked2 : rows2.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows3 : List (Nat × List Nat) := [
  (269,[2153]),
  (271,[97561, 48781, 24391, 3049]),
  (277,[1109]),
  (281,[3373]),
  (283,[3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, 37]),
  (293,[5861]),
  (307,[1229]),
  (311,[6221]),
  (313,[42569, 11]),
  (331,[589181, 11]),
  (337,[5393]),
  (347,[2777]),
  (349,[8377]),
  (353,[18347988927920572092886567162416695526372519913346248798338768106859275713914500070771500472538615219486721, 193]),
  (359,[585889, 1429])]

private theorem checked3 : rows3.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows4 : List (Nat × List Nat) := [
  (373,[1493]),
  (379,[4549]),
  (383,[4597]),
  (389,[17117]),
  (397,[11117]),
  (401,[3209]),
  (409,[1637]),
  (419,[53633, 1277]),
  (431,[91373, 97]),
  (433,[1733]),
  (439,[695377, 37]),
  (443,[773339215189, 17]),
  (449,[3593]),
  (457,[71293, 43]),
  (461,[14753])]

private theorem checked4 : rows4.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows5 : List (Nat × List Nat) := [
  (467,[252181, 18013]),
  (487,[1949]),
  (491,[3929]),
  (499,[1997]),
  (503,[6037]),
  (509,[4073]),
  (521,[16673]),
  (523,[8369]),
  (541,[1281089, 42703, 17]),
  (547,[67887077, 1616359, 17]),
  (563,[51797, 89]),
  (569,[170701, 89]),
  (571,[2384497, 47]),
  (577,[2309]),
  (587,[35221, 11])]

private theorem checked5 : rows5.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows6 : List (Nat × List Nat) := [
  (593,[23360190343863455255753897, 53]),
  (599,[4793]),
  (601,[7213]),
  (617,[86381, 4799]),
  (619,[2477]),
  (631,[328121, 18229, 1823]),
  (641,[62248793, 1487]),
  (643,[7981661881, 53]),
  (647,[854041, 53]),
  (659,[5273]),
  (673,[2693]),
  (677,[5417]),
  (683,[1951402384429, 195140238443, 2861]),
  (691,[11057]),
  (709,[2837])]

private theorem checked6 : rows6.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows7 : List (Nat × List Nat) := [
  (719,[8629]),
  (727,[2909]),
  (733,[627449, 47]),
  (739,[2957]),
  (751,[9013]),
  (761,[9133]),
  (769,[1508116661, 6444943, 11]),
  (773,[9277]),
  (787,[47221, 3373]),
  (809,[6473]),
  (811,[5336381, 331]),
  (823,[19753, 17]),
  (827,[36389, 1213]),
  (841,[366677, 1567]),
  (853,[3413])]

private theorem checked7 : rows7.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows8 : List (Nat × List Nat) := [
  (857,[4702664630197, 227]),
  (859,[41233, 53]),
  (863,[62137, 31069, 239]),
  (877,[136813, 67]),
  (881,[292493, 29]),
  (883,[3533]),
  (907,[36684968468392674349, 139]),
  (911,[29153, 43]),
  (919,[3677]),
  (929,[7433]),
  (937,[802073, 113]),
  (947,[189401, 31567, 1973]),
  (953,[20405494957, 139]),
  (967,[328781, 37]),
  (971,[19421, 83])]

private theorem checked8 : rows8.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows9 : List (Nat × List Nat) := [
  (977,[36716449417, 11]),
  (991,[27749, 37]),
  (997,[3989]),
  (1009,[12109]),
  (1019,[61141, 19]),
  (1031,[32993, 47]),
  (1033,[4133]),
  (1039,[4157]),
  (1049,[4640777, 347]),
  (1051,[92489, 3083]),
  (1063,[4253]),
  (1069,[25657, 12829]),
  (1087,[4349]),
  (1091,[13093]),
  (1093,[4373])]

private theorem checked9 : rows9.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows10 : List (Nat × List Nat) := [
  (1097,[114089, 3803]),
  (1103,[132361, 17]),
  (1109,[13309]),
  (1117,[67021, 23]),
  (1123,[4493]),
  (1129,[4517]),
  (1151,[36833, 877]),
  (1153,[152197, 76099, 761]),
  (1163,[37217, 6203]),
  (1171,[13152673, 19]),
  (1181,[1369961, 11]),
  (1187,[9497]),
  (1193,[55665356141, 11]),
  (1201,[2786321, 11]),
  (1217,[321289, 19])]

private theorem checked10 : rows10.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows11 : List (Nat × List Nat) := [
  (1223,[44029, 17]),
  (1229,[9833]),
  (1231,[34469, 383]),
  (1249,[529577, 467]),
  (1259,[28277141, 1559]),
  (1277,[61297, 30649, 613]),
  (1283,[35564761, 23]),
  (1289,[10313]),
  (1291,[15493]),
  (1297,[5189]),
  (1301,[947129, 131]),
  (1303,[67757, 23]),
  (1307,[109789, 10979]),
  (1319,[31657, 11]),
  (1321,[592880653, 47])]

private theorem checked11 : rows11.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows12 : List (Nat × List Nat) := [
  (1327,[5309]),
  (1361,[157877, 179]),
  (1367,[82021, 41011, 10253]),
  (1399,[1163969, 479]),
  (1409,[11273]),
  (1423,[5693]),
  (1427,[713501, 73]),
  (1429,[5717]),
  (1433,[110366155999741, 19]),
  (1439,[34537, 2467]),
  (1451,[133493, 19]),
  (1453,[5813]),
  (1459,[30277164043193, 53]),
  (1471,[23537, 3923]),
  (1481,[3424073, 31])]

private theorem checked12 : rows12.all (rowB' (nodes.map Node.number))=true := by decide +kernel

private def rows13 : List (Nat × List Nat) := [
  (1483,[26071141, 13035571, 11]),
  (1487,[11897]),
  (1489,[59561, 1103]),
  (1493,[47777, 7963]),
  (1499,[36123396542237915182866917, 29]),
  (1511,[18133, 9067])]

private theorem checked13 : rows13.all (rowB' (nodes.map Node.number))=true := by decide +kernel

def rows : List (Nat × List Nat) := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13

theorem rows_checked : rows.all (rowB' (nodes.map Node.number))=true := by
  simp only [rows,List.all_append,checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13,Bool.and_self]

private def Cover (d : Nat) : Prop := 2≤d → (d%8=1 ∨ d%8=3) →
    3∣d ∨ 5∣d ∨ 7∣d ∨ rows.any (fun r => decide (d%r.1=0))=true

private instance (d : Nat) : Decidable (Cover d) := by unfold Cover; infer_instance

private theorem cover0 : ∀ i : Fin 32, 0*32+i.val<1523 → Cover (0*32+i.val) := by decide +kernel
private theorem cover1 : ∀ i : Fin 32, 1*32+i.val<1523 → Cover (1*32+i.val) := by decide +kernel
private theorem cover2 : ∀ i : Fin 32, 2*32+i.val<1523 → Cover (2*32+i.val) := by decide +kernel
private theorem cover3 : ∀ i : Fin 32, 3*32+i.val<1523 → Cover (3*32+i.val) := by decide +kernel
private theorem cover4 : ∀ i : Fin 32, 4*32+i.val<1523 → Cover (4*32+i.val) := by decide +kernel
private theorem cover5 : ∀ i : Fin 32, 5*32+i.val<1523 → Cover (5*32+i.val) := by decide +kernel
private theorem cover6 : ∀ i : Fin 32, 6*32+i.val<1523 → Cover (6*32+i.val) := by decide +kernel
private theorem cover7 : ∀ i : Fin 32, 7*32+i.val<1523 → Cover (7*32+i.val) := by decide +kernel
private theorem cover8 : ∀ i : Fin 32, 8*32+i.val<1523 → Cover (8*32+i.val) := by decide +kernel
private theorem cover9 : ∀ i : Fin 32, 9*32+i.val<1523 → Cover (9*32+i.val) := by decide +kernel
private theorem cover10 : ∀ i : Fin 32, 10*32+i.val<1523 → Cover (10*32+i.val) := by decide +kernel
private theorem cover11 : ∀ i : Fin 32, 11*32+i.val<1523 → Cover (11*32+i.val) := by decide +kernel
private theorem cover12 : ∀ i : Fin 32, 12*32+i.val<1523 → Cover (12*32+i.val) := by decide +kernel
private theorem cover13 : ∀ i : Fin 32, 13*32+i.val<1523 → Cover (13*32+i.val) := by decide +kernel
private theorem cover14 : ∀ i : Fin 32, 14*32+i.val<1523 → Cover (14*32+i.val) := by decide +kernel
private theorem cover15 : ∀ i : Fin 32, 15*32+i.val<1523 → Cover (15*32+i.val) := by decide +kernel
private theorem cover16 : ∀ i : Fin 32, 16*32+i.val<1523 → Cover (16*32+i.val) := by decide +kernel
private theorem cover17 : ∀ i : Fin 32, 17*32+i.val<1523 → Cover (17*32+i.val) := by decide +kernel
private theorem cover18 : ∀ i : Fin 32, 18*32+i.val<1523 → Cover (18*32+i.val) := by decide +kernel
private theorem cover19 : ∀ i : Fin 32, 19*32+i.val<1523 → Cover (19*32+i.val) := by decide +kernel
private theorem cover20 : ∀ i : Fin 32, 20*32+i.val<1523 → Cover (20*32+i.val) := by decide +kernel
private theorem cover21 : ∀ i : Fin 32, 21*32+i.val<1523 → Cover (21*32+i.val) := by decide +kernel
private theorem cover22 : ∀ i : Fin 32, 22*32+i.val<1523 → Cover (22*32+i.val) := by decide +kernel
private theorem cover23 : ∀ i : Fin 32, 23*32+i.val<1523 → Cover (23*32+i.val) := by decide +kernel
private theorem cover24 : ∀ i : Fin 32, 24*32+i.val<1523 → Cover (24*32+i.val) := by decide +kernel
private theorem cover25 : ∀ i : Fin 32, 25*32+i.val<1523 → Cover (25*32+i.val) := by decide +kernel
private theorem cover26 : ∀ i : Fin 32, 26*32+i.val<1523 → Cover (26*32+i.val) := by decide +kernel
private theorem cover27 : ∀ i : Fin 32, 27*32+i.val<1523 → Cover (27*32+i.val) := by decide +kernel
private theorem cover28 : ∀ i : Fin 32, 28*32+i.val<1523 → Cover (28*32+i.val) := by decide +kernel
private theorem cover29 : ∀ i : Fin 32, 29*32+i.val<1523 → Cover (29*32+i.val) := by decide +kernel
private theorem cover30 : ∀ i : Fin 32, 30*32+i.val<1523 → Cover (30*32+i.val) := by decide +kernel
private theorem cover31 : ∀ i : Fin 32, 31*32+i.val<1523 → Cover (31*32+i.val) := by decide +kernel
private theorem cover32 : ∀ i : Fin 32, 32*32+i.val<1523 → Cover (32*32+i.val) := by decide +kernel
private theorem cover33 : ∀ i : Fin 32, 33*32+i.val<1523 → Cover (33*32+i.val) := by decide +kernel
private theorem cover34 : ∀ i : Fin 32, 34*32+i.val<1523 → Cover (34*32+i.val) := by decide +kernel
private theorem cover35 : ∀ i : Fin 32, 35*32+i.val<1523 → Cover (35*32+i.val) := by decide +kernel
private theorem cover36 : ∀ i : Fin 32, 36*32+i.val<1523 → Cover (36*32+i.val) := by decide +kernel
private theorem cover37 : ∀ i : Fin 32, 37*32+i.val<1523 → Cover (37*32+i.val) := by decide +kernel
private theorem cover38 : ∀ i : Fin 32, 38*32+i.val<1523 → Cover (38*32+i.val) := by decide +kernel
private theorem cover39 : ∀ i : Fin 32, 39*32+i.val<1523 → Cover (39*32+i.val) := by decide +kernel
private theorem cover40 : ∀ i : Fin 32, 40*32+i.val<1523 → Cover (40*32+i.val) := by decide +kernel
private theorem cover41 : ∀ i : Fin 32, 41*32+i.val<1523 → Cover (41*32+i.val) := by decide +kernel
private theorem cover42 : ∀ i : Fin 32, 42*32+i.val<1523 → Cover (42*32+i.val) := by decide +kernel
private theorem cover43 : ∀ i : Fin 32, 43*32+i.val<1523 → Cover (43*32+i.val) := by decide +kernel
private theorem cover44 : ∀ i : Fin 32, 44*32+i.val<1523 → Cover (44*32+i.val) := by decide +kernel
private theorem cover45 : ∀ i : Fin 32, 45*32+i.val<1523 → Cover (45*32+i.val) := by decide +kernel
private theorem cover46 : ∀ i : Fin 32, 46*32+i.val<1523 → Cover (46*32+i.val) := by decide +kernel
private theorem cover47 : ∀ i : Fin 32, 47*32+i.val<1523 → Cover (47*32+i.val) := by decide +kernel

private theorem block (k : Nat) : k<48 → ∀ i : Fin 32, k*32+i.val<1523 → Cover (k*32+i.val) := by
  match k with
  | 0 => exact fun _ => cover0
  | 1 => exact fun _ => cover1
  | 2 => exact fun _ => cover2
  | 3 => exact fun _ => cover3
  | 4 => exact fun _ => cover4
  | 5 => exact fun _ => cover5
  | 6 => exact fun _ => cover6
  | 7 => exact fun _ => cover7
  | 8 => exact fun _ => cover8
  | 9 => exact fun _ => cover9
  | 10 => exact fun _ => cover10
  | 11 => exact fun _ => cover11
  | 12 => exact fun _ => cover12
  | 13 => exact fun _ => cover13
  | 14 => exact fun _ => cover14
  | 15 => exact fun _ => cover15
  | 16 => exact fun _ => cover16
  | 17 => exact fun _ => cover17
  | 18 => exact fun _ => cover18
  | 19 => exact fun _ => cover19
  | 20 => exact fun _ => cover20
  | 21 => exact fun _ => cover21
  | 22 => exact fun _ => cover22
  | 23 => exact fun _ => cover23
  | 24 => exact fun _ => cover24
  | 25 => exact fun _ => cover25
  | 26 => exact fun _ => cover26
  | 27 => exact fun _ => cover27
  | 28 => exact fun _ => cover28
  | 29 => exact fun _ => cover29
  | 30 => exact fun _ => cover30
  | 31 => exact fun _ => cover31
  | 32 => exact fun _ => cover32
  | 33 => exact fun _ => cover33
  | 34 => exact fun _ => cover34
  | 35 => exact fun _ => cover35
  | 36 => exact fun _ => cover36
  | 37 => exact fun _ => cover37
  | 38 => exact fun _ => cover38
  | 39 => exact fun _ => cover39
  | 40 => exact fun _ => cover40
  | 41 => exact fun _ => cover41
  | 42 => exact fun _ => cover42
  | 43 => exact fun _ => cover43
  | 44 => exact fun _ => cover44
  | 45 => exact fun _ => cover45
  | 46 => exact fun _ => cover46
  | 47 => exact fun _ => cover47
  | k+48 => omega

private theorem cover (d : Fin 1523) : Cover d.val := by
  have e : d.val/32*32+d.val%32=d.val := by omega
  have h := block (d.val/32) (by omega) ⟨d.val%32, Nat.mod_lt _ (by decide)⟩
  simp only at h
  simpa only [e] using h (by omega)

theorem divisor_lower (lucas : Lucas) {u : Nat} (no3 : ¬3∣u) (no5 : ¬5∣u) (no7 : ¬7∣u)
    (residues : ∀ d, d∣u → d%8=1 ∨ d%8=3)
    (noRow : ∀ r, rowB r=true → ¬r.1∣u) {d : Nat} (hd : d∣u) (nontrivial : 2≤d) : 1523≤d := by
  by_cases lt : d<1523
  · rcases cover ⟨d,lt⟩ nontrivial (residues d hd) with h|h|h|h
    · exact (no3 (Nat.dvd_trans h hd)).elim
    · exact (no5 (Nat.dvd_trans h hd)).elim
    · exact (no7 (Nat.dvd_trans h hd)).elim
    · obtain ⟨r,hr,hdiv⟩ := List.any_eq_true.mp h
      have certified := row_transfer (numbers_checked lucas) r (List.all_eq_true.mp rows_checked r hr)
      exact (noRow r certified (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdiv)) hd)).elim
  · omega

theorem exponent_lower (lucas : Lucas) {a : Nat} (ha : a%4=2) (h20 : a%20≠10) (h28 : a%28≠14)
    (h64 : 64≤a) (h3 : ¬3∣a) (residues : ∀ d, d∣a/2 → d%8=1 ∨ d%8=3)
    (noRow : ∀ r, rowB r=true → ¬r.1∣a/2) : (∀ d, d∣a/2 → 2≤d → 1523≤d) ∧ 3046≤a := by
  have lower := fun {d : Nat} (hd : d∣a/2) (hn : 2≤d) =>
    divisor_lower lucas (u:=a/2) (by omega) (by omega) (by omega) residues noRow hd hn
  have m := lower (Nat.dvd_refl (a/2)) (by omega)
  exact ⟨fun _ => lower, by omega⟩

end Repeated41Tail1523
