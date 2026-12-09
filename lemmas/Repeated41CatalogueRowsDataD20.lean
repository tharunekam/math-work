import Repeated41CatalogueCertificatesD20
import Repeated41TailRows
import Support53791CatalogueInputs

/-! Checked order certificates for all 305 catalogue entries and the twelve anchors. -/

namespace Repeated41CatalogueRowsD20
open Repeated41CatalogueOrderD20 Erdos1052.Support53791.Catalogue
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def b0 : List (Nat × Row) := [
  (3, .odd 1),
  (5, .five),
  (7, .odd 3),
  (13, .small 3),
  (127, .odd 7),
  (163, .odd 81),
  (1303, .odd 651),
  (3301, .small 165),
  (3361, .small 42),
  (8191, .odd 13),
  (26407, .odd 1467),
  (41983, .odd 20991)]
private theorem checked0 : b0.all (fun r => valid r.1 r.2) = true := by rfl

private def b1 : List (Nat × Row) := [
  (52813, .split 3 4401),
  (53791, .odd 26895),
  (107581, .split 3 8965),
  (131071, .odd 17),
  (166783, .odd 83391),
  (215161, .odd 8965),
  (262111, .odd 43685),
  (524221, .split 3 43685),
  (524287, .odd 19),
  (541363, .odd 90227),
  (671743, .odd 335871),
  (860647, .odd 430323)]
private theorem checked1 : b1.all (fun r => valid r.1 r.2) = true := by rfl

private def b2 : List (Nat × Row) := [
  (1048447, .odd 524223),
  (1048573, .split 3 87381),
  (2096893, .split 3 174741),
  (4194271, .odd 2097135),
  (10747903, .odd 5373951),
  (13520383, .odd 6760191),
  (13676287, .odd 6838143),
  (13770751, .odd 6885375),
  (16777183, .odd 8388591),
  (27538141, .split 3 327835),
  (27540607, .odd 13770303),
  (27540847, .odd 13770423)]
private theorem checked2 : b2.all (fun r => valid r.1 r.2) = true := by rfl

private def b3 : List (Nat × Row) := [
  (27540991, .odd 13770495),
  (33554167, .odd 5592361),
  (55081981, .split 3 918033),
  (67108351, .odd 6710835),
  (69291967, .odd 11548661),
  (85983067, .odd 14330511),
  (88757287, .odd 14792881),
  (88783531, .odd 44391765),
  (90424351, .odd 1808487),
  (108161023, .odd 18026837),
  (108163063, .odd 487221),
  (138589183, .odd 69294591)]
private theorem checked3 : b3.all (fun r => valid r.1 r.2) = true := by rfl

private def b4 : List (Nat × Row) := [
  (141108223, .odd 23518037),
  (141146107, .odd 70573053),
  (177507853, .split 3 14792321),
  (180845341, .split 3 15070445),
  (343890451, .odd 171945225),
  (355029151, .odd 177514575),
  (440532991, .odd 73422165),
  (440655871, .odd 73442645),
  (536866807, .odd 89477801),
  (560717383, .odd 280358691),
  (564582463, .odd 94097077),
  (718218811, .odd 39901045)]
private theorem checked4 : b4.all (fun r => valid r.1 r.2) = true := by rfl

private def b5 : List (Nat × Row) := [
  (881220511, .odd 440610255),
  (1073733343, .odd 536866671),
  (1375555903, .odd 229259317),
  (1420485343, .odd 710242671),
  (1730576383, .odd 865288191),
  (1750562257, .split 3 36470047),
  (1762131967, .odd 293688661),
  (1762391941, .split 5 29373199),
  (1762431001, .odd 220303875),
  (1762653631, .odd 881326815),
  (2147205121, .split 2 134200320),
  (2147477503, .odd 21053701)]
private theorem checked5 : b5.all (fun r => valid r.1 r.2) = true := by rfl

private def b6 : List (Nat × Row) := [
  (2147483647, .odd 31),
  (2217342943, .odd 1108671471),
  (2242838263, .odd 1121419131),
  (2242911067, .odd 1121455533),
  (2258403163, .odd 1129201581),
  (2751458011, .odd 1375729005),
  (2789265781, .split 3 46487763),
  (2840917873, .split 3 59185789),
  (2841072991, .odd 1420536495),
  (3501124513, .split 2 218820282),
  (3524237047, .odd 587372841),
  (3524263927, .odd 1762131963)]
private theorem checked6 : b6.all (fun r => valid r.1 r.2) = true := by rfl

private def b7 : List (Nat × Row) := [
  (3524783881, .odd 440597985),
  (3524878813, .split 3 293739901),
  (4434496357, .exceptional),
  (4434685951, .odd 739114325),
  (4485822463, .odd 2242911231),
  (4514911963, .odd 752485327),
  (4516659547, .odd 2258329773),
  (5502883387, .odd 2751441693),
  (5681991493, .split 3 473499291),
  (5682146047, .odd 2841073023),
  (5785329631, .odd 2892664815),
  (7047660733, .split 3 587305061)]
private theorem checked7 : b7.all (fun r => valid r.1 r.2) = true := by rfl

private def b8 : List (Nat × Row) := [
  (7050395647, .odd 3525197823),
  (7050457087, .odd 1175076181),
  (7414796863, .odd 1235799477),
  (8588877823, .odd 4294438911),
  (8971478143, .odd 1495246357),
  (11004499711, .odd 366816657),
  (11005766773, .split 11 11911003),
  (11005767103, .odd 5502883551),
  (11005769563, .odd 5502884781),
  (11286356671, .odd 1881059445),
  (11363667583, .odd 1893944597),
  (11573779141, .split 3 192896319)]
private theorem checked8 : b8.all (fun r => valid r.1 r.2) = true := by rfl

private def b9 : List (Nat × Row) := [
  (11574101887, .odd 1929016981),
  (14095254247, .odd 7047627123),
  (14097055711, .odd 7048527855),
  (14099448007, .odd 7049724003),
  (14100790783, .odd 2350131797),
  (14101229047, .odd 7050614523),
  (14555644027, .odd 2425940671),
  (14556168343, .odd 7278084171),
  (14556195067, .odd 1039728219),
  (14825182783, .odd 7412591391),
  (17616621157, .split 3 1468051763),
  (17739415423, .odd 8869707711)]
private theorem checked9 : b9.all (fun r => valid r.1 r.2) = true := by rfl

private def b10 : List (Nat × Row) := [
  (17942789503, .odd 8971394751),
  (21860670751, .odd 3643445125),
  (22008999421, .split 3 1834083285),
  (22011665407, .odd 3668610901),
  (22728584191, .odd 3788097365),
  (23141748571, .odd 3856958095),
  (27690577141, .split 3 461509619),
  (27690715783, .odd 1538373099),
  (28194111487, .odd 14097055743),
  (28198271047, .odd 14099135523),
  (28198271071, .odd 2819827107),
  (28202284927, .odd 14101142463)]
private theorem checked10 : b10.all (fun r => valid r.1 r.2) = true := by rfl

private def b11 : List (Nat × Row) := [
  (28202458093, .split 3 2350204841),
  (28202458111, .odd 14101229055),
  (28202498047, .odd 14101249023),
  (35233242313, .odd 4404155289),
  (35234118097, .split 2 2202132381),
  (35477434801, .split 2 2217339675),
  (35477487607, .odd 17738743803),
  (35478831103, .odd 17739415551),
  (35886577087, .odd 17943288543),
  (43721299807, .odd 533186583),
  (44017977727, .odd 22008988863),
  (45145426687, .odd 22572713343)]
private theorem checked11 : b11.all (fun r => valid r.1 r.2) = true := by rfl

private def b12 : List (Nat × Row) := [
  (45455931943, .odd 22727965971),
  (45455984767, .odd 22727992383),
  (45979404571, .odd 170294091),
  (46282637047, .odd 7713772841),
  (46295923423, .odd 7715987237),
  (46297267711, .odd 23148633855),
  (55371684223, .odd 9228614037),
  (55379492863, .odd 27689746431),
  (56396326981, .split 5 939938783),
  (56396542093, .split 3 4699711841),
  (56396743621, .split 3 671389805),
  (56398112767, .odd 28199056383)]
private theorem checked12 : b12.all (fun r => valid r.1 r.2) = true := by rfl

private def b13 : List (Nat × Row) := [
  (56404556407, .odd 28202278203),
  (56404569853, .split 3 4700380821),
  (57182008237, .split 3 4765167353),
  (68718952447, .odd 11453158741),
  (70468236193, .split 2 1468088254),
  (71771447281, .split 2 263865615),
  (72266552767, .odd 36133276383),
  (88046156347, .odd 44023078173),
  (88046661631, .odd 8804666163),
  (90912339247, .odd 45456169623),
  (91932007807, .odd 15322001301),
  (91956796207, .odd 15326132701)]
private theorem checked13 : b13.all (fun r => valid r.1 r.2) = true := by rfl

private def b14 : List (Nat × Row) := [
  (92564306143, .odd 1402489487),
  (92591523931, .odd 3086384131),
  (92591954431, .odd 46295977215),
  (92594535421, .split 3 7716211285),
  (110749553503, .odd 55374776751),
  (110756571697, .split 2 2307428577),
  (112776445687, .odd 18796074281),
  (112794025153, .split 2 7049626572),
  (112806330367, .odd 18801055061),
  (112807313407, .odd 56403656703),
  (112807903231, .odd 1709210655),
  (115680775201, .split 2 7230048450)]
private theorem checked14 : b14.all (fun r => valid r.1 r.2) = true := by rfl

private def b15 : List (Nat × Row) := [
  (116442947407, .odd 19407157901),
  (116449346743, .odd 58224673371),
  (137422045183, .odd 22903674197),
  (137437872127, .odd 22906312021),
  (140941819903, .odd 70470909951),
  (143542316023, .odd 10253022573),
  (144533110783, .odd 72266555391),
  (144537799543, .odd 24089633257),
  (149245117291, .odd 74622558645),
  (174884317441, .split 2 1561467120),
  (174885199231, .odd 87442599615),
  (176092268383, .odd 88046134191)]
private theorem checked15 : b15.all (fun r => valid r.1 r.2) = true := by rfl

private def b16 : List (Nat × Row) := [
  (176093323261, .split 3 14674443605),
  (178513010047, .odd 89256505023),
  (181822110583, .odd 30303685097),
  (181824342631, .odd 2597490609),
  (181824678493, .split 23 658785067),
  (181829009407, .odd 8264954973),
  (183864015871, .odd 18386401587),
  (183913378723, .odd 91956689361),
  (183913592413, .split 3 15326132701),
  (185180466271, .odd 30863411045),
  (221513775103, .odd 110756887551),
  (221524610533, .split 3 18460384211)]
private theorem checked16 : b16.all (fun r => valid r.1 r.2) = true := by rfl

private def b17 : List (Nat × Row) := [
  (224043606691, .odd 22404360669),
  (224044736323, .odd 112022368161),
  (224065622047, .odd 5334895763),
  (225583829161, .odd 1879865243),
  (225585906463, .odd 112792953231),
  (225586168567, .odd 37597694761),
  (225588265471, .odd 37598044245),
  (225610939447, .odd 112805469723),
  (225612660703, .odd 112806330351),
  (225614618623, .odd 112807309311),
  (225615798271, .odd 112807899135),
  (225618225631, .odd 112809112815)]
private theorem checked17 : b17.all (fun r => valid r.1 r.2) = true := by rfl

private def b18 : List (Nat × Row) := [
  (225618276061, .split 3 1253434867),
  (225619664887, .odd 112809832443),
  (228732786367, .odd 114366393183),
  (231301489921, .split 2 722817156),
  (274810540063, .odd 137405270031),
  (274842255487, .odd 137421127743),
  (274842779647, .odd 137421389823),
  (274842779713, .split 2 4294418433),
  (281865938503, .odd 140932969251),
  (281865938527, .odd 140932969263),
  (281867625937, .odd 17616726621),
  (281872965631, .odd 140936482815)]
private theorem checked18 : b18.all (fun r => valid r.1 r.2) = true := by rfl

private def b19 : List (Nat × Row) := [
  (283814524351, .odd 47302420725),
  (289074798931, .odd 48179133155),
  (289075604863, .odd 144537802431),
  (349768636807, .odd 58294772801),
  (352186310491, .odd 176093155245),
  (352187285503, .odd 176093642751),
  (361162746367, .odd 60193791061),
  (361163410897, .split 59 127529453),
  (363649356991, .odd 60608226165),
  (363657347071, .odd 60609557845),
  (363657992407, .odd 60609665401),
  (370261076281, .split 29 106396861)]
private theorem checked19 : b19.all (fun r => valid r.1 r.2) = true := by rfl

private def b20 : List (Nat × Row) := [
  (370359211231, .odd 61726535205),
  (370360932541, .split 5 6172682209),
  (370378118731, .odd 185189059365),
  (448087335727, .odd 74681222621),
  (448141918207, .odd 224070959103),
  (451104493183, .odd 225552246591),
  (451104896503, .odd 25061383139),
  (451167658321, .split 2 28197978645),
  (451169755207, .odd 225584877603),
  (451184488063, .odd 225592244031),
  (451225321471, .odd 25068073415),
  (451231612927, .odd 75205268821)]
private theorem checked20 : b20.all (fun r => valid r.1 r.2) = true := by rfl

private def b21 : List (Nat × Row) := [
  (451236451261, .split 3 37603037605),
  (454318868077, .split 3 37859905673),
  (462576708757, .split 3 38548059063),
  (462602979841, .split 2 3614085780),
  (465771789631, .odd 11089804515),
  (465780602173, .split 3 38815050181),
  (471291722623, .odd 235645861311),
  (474392068987, .odd 21563275863),
  (474397029823, .odd 237198514911),
  (549686607871, .odd 274843303935),
  (563745931261, .split 149 63058829),
  (567591461707, .odd 94598576951)]
private theorem checked21 : b21.all (fun r => valid r.1 r.2) = true := by rfl

private def b22 : List (Nat × Row) := [
  (567629053951, .odd 18920968465),
  (567635471107, .odd 283817735553),
  (567639793663, .odd 94606632277),
  (567659673571, .odd 56765967357),
  (574171578247, .odd 287085789123),
  (574171599103, .odd 287085799551),
  (578064556483, .odd 289032278241),
  (578080676863, .odd 289040338431),
  (578134269463, .odd 289067134731),
  (578146841023, .odd 289073420511),
  (607832487421, .split 3 10130541457),
  (607996388281, .split 3 25333182845)]
private theorem checked22 : b22.all (fun r => valid r.1 r.2) = true := by rfl

private def b23 : List (Nat × Row) := [
  (699452210437, .split 3 8326812029),
  (699537450823, .odd 49966960773),
  (704287981471, .odd 117381330245),
  (704356515871, .odd 352178257935),
  (704372621311, .odd 352186310655),
  (714065507761, .odd 44629094235),
  (727225910611, .odd 72722591061),
  (727274975743, .odd 121212495957),
  (727288443313, .odd 15151842569),
  (727288495963, .odd 363644247981),
  (735650950591, .odd 367825475295),
  (735661207807, .odd 367830603903)]
private theorem checked23 : b23.all (fun r => valid r.1 r.2) = true := by rfl

private def b24 : List (Nat × Row) := [
  (740535954271, .odd 370267977135),
  (740734774783, .odd 123455795797),
  (740756237461, .split 3 61729686455),
  (886098468511, .odd 443049234255),
  (896174671453, .split 3 74681222621),
  (896176380991, .odd 13578430015),
  (896282502151, .odd 448141251075),
  (902366394367, .odd 451183197183),
  (902368493731, .odd 90236849373),
  (902463225847, .odd 64461658989),
  (902478271231, .odd 451239135615),
  (902479937503, .odd 150413322917)]
private theorem checked24 : b24.all (fun r => valid r.1 r.2) = true := by rfl

private def b25 : List (Nat × Row) := [
  (925170935047, .odd 154195155841),
  (925205959687, .odd 154200993281),
  (925428678871, .odd 462714339435),
  (942565922503, .odd 471282961251),
  (948794059483, .odd 158132343247),
  (2, .two),
  (41, .small 5),
  (8191, .odd 13),
  (3, .odd 1),
  (5, .five),
  (7, .odd 3),
  (13, .small 3)]
private theorem checked25 : b25.all (fun r => valid r.1 r.2) = true := by rfl

private def b26 : List (Nat × Row) := [
  (127, .odd 7),
  (163, .odd 81),
  (1303, .odd 651),
  (3301, .small 165),
  (3361, .small 42)]
private theorem checked26 : b26.all (fun r => valid r.1 r.2) = true := by rfl

private def rows := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26

private theorem matching : rows.map Prod.fst = primes ++ Repeated41TailRows.anchors := by rfl

private theorem checked_append {xs ys : List (Nat × Row)}
    (hx : xs.all (fun r => valid r.1 r.2) = true) (hy : ys.all (fun r => valid r.1 r.2) = true) :
    (xs ++ ys).all (fun r => valid r.1 r.2) = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

private theorem checked : rows.all (fun r => valid r.1 r.2) = true :=
  checked_append checked0 (checked_append checked1 (checked_append checked2 (checked_append checked3 (checked_append checked4 (checked_append checked5 (checked_append checked6 (checked_append checked7 (checked_append checked8 (checked_append checked9 (checked_append checked10 (checked_append checked11 (checked_append checked12 (checked_append checked13 (checked_append checked14 (checked_append checked15 (checked_append checked16 (checked_append checked17 (checked_append checked18 (checked_append checked19 (checked_append checked20 (checked_append checked21 (checked_append checked22 (checked_append checked23 (checked_append checked24 (checked_append checked25 (checked26))))))))))))))))))))))))))

/-- The first factor of each split certificate stays below the minimum possible prime index. -/
def boundedSplit : Row → Bool
  | .split a _ => decide (2 ≤ a ∧ a < 2657)
  | _ => true

theorem certified_row (p : Nat) (mem : p ∈ primes ∨ p ∈ Repeated41TailRows.anchors) :
    ∃ r : Row, valid p r = true ∧ boundedSplit r = true := by
  have small : rows.all (fun q => boundedSplit q.2) = true := by rfl
  have h : p ∈ rows.map Prod.fst := matching.symm ▸ List.mem_append.mpr mem
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  subst p
  exact ⟨r.2, List.all_eq_true.mp checked r hr, List.all_eq_true.mp small r hr⟩

#print axioms certified_row
end Repeated41CatalogueRowsD20
