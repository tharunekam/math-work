import CyclicFibreKernel
import Batteries.Tactic.OpenPrivate

namespace VegaHomSupports
open VegaC00Primitive
open VegaCyclicFibres
open private all_at from CyclicFibreKernel
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def supports : List Record := [
  (895,67250264),
  (1471,2168501008),
  (1759,537925140),
  (3455,12885176481),
  (3579,35474382857),
  (3582,25791699072),
  (3935,9730795608),
  (3951,39091176585),
  (3963,39091176457),
  (3965,38672106050),
  (4055,26361466900),
  (4061,35507413568),
  (4863,68721715288),
  (5055,68862095521),
  (5103,275205096018),
  (5115,275021366281),
  (5117,275205096002),
  (5879,208441282580),
  (5885,278369804864),
  (6075,278638174217),
  (6078,208775714944),
  (6651,223412273664),
  (6653,68755261699),
  (6654,68755269720),
  (6909,300924666432),
  (7099,301193035785),
  (7127,69258977484),
  (7131,69258970660),
  (7133,163800420356),
  (7155,86036283428),
  (7164,86337685760),
  (7423,12889370785),
  (7547,244847738889),
  (7638,227669442632),
  (7663,147157418020),
  (7676,278101369408),
  (7799,9933168844),
  (7803,9933162020),
  (7805,166967197697),
  (7862,164559388744),
  (7919,39057622153),
  (7923,35440828425),
  (7995,225955584000),
  (7997,9730853123),
  (7998,9730861144),
  (8029,244880769600),
  (8051,147421659172),
  (8060,147120261376),
  (8095,71009579169),
  (8111,88183242788),
  (8124,35506889280),
  (8143,275021300873),
  (8147,278638108681),
  (8163,147425853476),
  (8172,88485169408),
  (8176,149535670272)]

noncomputable def verifies (r : Record) : Bool :=
  every 13 (fun i => every 13 (fun j =>
    either (no (both (both (bit r.1 i) (bit r.1 j)) (edge i j))) (cycleTest r i j)))

private theorem row0 : verifies (895,67250264) = true := rfl
private theorem row1 : verifies (1471,2168501008) = true := rfl
private theorem row2 : verifies (1759,537925140) = true := rfl
private theorem row3 : verifies (3455,12885176481) = true := rfl
private theorem row4 : verifies (3579,35474382857) = true := rfl
private theorem row5 : verifies (3582,25791699072) = true := rfl
private theorem row6 : verifies (3935,9730795608) = true := rfl
private theorem row7 : verifies (3951,39091176585) = true := rfl
private theorem row8 : verifies (3963,39091176457) = true := rfl
private theorem row9 : verifies (3965,38672106050) = true := rfl
private theorem row10 : verifies (4055,26361466900) = true := rfl
private theorem row11 : verifies (4061,35507413568) = true := rfl
private theorem row12 : verifies (4863,68721715288) = true := rfl
private theorem row13 : verifies (5055,68862095521) = true := rfl
private theorem row14 : verifies (5103,275205096018) = true := rfl
private theorem row15 : verifies (5115,275021366281) = true := rfl
private theorem row16 : verifies (5117,275205096002) = true := rfl
private theorem row17 : verifies (5879,208441282580) = true := rfl
private theorem row18 : verifies (5885,278369804864) = true := rfl
private theorem row19 : verifies (6075,278638174217) = true := rfl
private theorem row20 : verifies (6078,208775714944) = true := rfl
private theorem row21 : verifies (6651,223412273664) = true := rfl
private theorem row22 : verifies (6653,68755261699) = true := rfl
private theorem row23 : verifies (6654,68755269720) = true := rfl
private theorem row24 : verifies (6909,300924666432) = true := rfl
private theorem row25 : verifies (7099,301193035785) = true := rfl
private theorem row26 : verifies (7127,69258977484) = true := rfl
private theorem row27 : verifies (7131,69258970660) = true := rfl
private theorem row28 : verifies (7133,163800420356) = true := rfl
private theorem row29 : verifies (7155,86036283428) = true := rfl
private theorem row30 : verifies (7164,86337685760) = true := rfl
private theorem row31 : verifies (7423,12889370785) = true := rfl
private theorem row32 : verifies (7547,244847738889) = true := rfl
private theorem row33 : verifies (7638,227669442632) = true := rfl
private theorem row34 : verifies (7663,147157418020) = true := rfl
private theorem row35 : verifies (7676,278101369408) = true := rfl
private theorem row36 : verifies (7799,9933168844) = true := rfl
private theorem row37 : verifies (7803,9933162020) = true := rfl
private theorem row38 : verifies (7805,166967197697) = true := rfl
private theorem row39 : verifies (7862,164559388744) = true := rfl
private theorem row40 : verifies (7919,39057622153) = true := rfl
private theorem row41 : verifies (7923,35440828425) = true := rfl
private theorem row42 : verifies (7995,225955584000) = true := rfl
private theorem row43 : verifies (7997,9730853123) = true := rfl
private theorem row44 : verifies (7998,9730861144) = true := rfl
private theorem row45 : verifies (8029,244880769600) = true := rfl
private theorem row46 : verifies (8051,147421659172) = true := rfl
private theorem row47 : verifies (8060,147120261376) = true := rfl
private theorem row48 : verifies (8095,71009579169) = true := rfl
private theorem row49 : verifies (8111,88183242788) = true := rfl
private theorem row50 : verifies (8124,35506889280) = true := rfl
private theorem row51 : verifies (8143,275021300873) = true := rfl
private theorem row52 : verifies (8147,278638108681) = true := rfl
private theorem row53 : verifies (8163,147425853476) = true := rfl
private theorem row54 : verifies (8172,88485169408) = true := rfl
private theorem row55 : verifies (8176,149535670272) = true := rfl

theorem full_list : supports.all verifies = true := by
  simp only [supports,List.all_cons,List.all_nil,Bool.true_and,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55]

theorem edge_forward {r : Record} (mem : r∈supports) (i j : Fin 13)
    (hi : bit r.1 i.val=true) (hj : bit r.1 j.val=true) (he : edge i.val j.val=true) :
    cycleTest r i.val j.val=true := by
  have checked := List.all_eq_true.mp full_list r mem
  have row := all_at 13 _ checked i.val i.isLt
  have pair := all_at 13 _ row j.val j.isLt
  simpa only [hi,hj,he,both,no,either] using pair

end VegaHomSupports
#print axioms VegaHomSupports.full_list
#print axioms VegaHomSupports.edge_forward
