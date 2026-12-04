module

public import LinearWheelTile

@[expose] public section
namespace W49.LowerWheelCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_0 : Excludes 1 3 :=
  W49.LinearWheelTile.excludes_block 1 2 [r19] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1 : Excludes 3 28 :=
  W49.LinearWheelTile.excludes_block 3 25 [r17, r19, r31] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2 : Excludes 28 278 :=
  W49.LinearWheelTile.excludes_block 28 250 [r17, r19, r23, r29, r31, r41] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3 : Excludes 278 2776 :=
  W49.LinearWheelTile.excludes_block 278 2498 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r97, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4 : Excludes 2776 27751 :=
  W49.LinearWheelTile.excludes_block 2776 24975 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r109, r113, r163, r173, r277, r337] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5 : Excludes 27751 93287 :=
  W49.LinearWheelTile.excludes_block 27751 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r109, r113, r127, r131, r139, r149, r157, r163, r167, r173, r179, r193, r197, r227, r229, r251, r263, r359] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_6 : Excludes 93287 158823 :=
  W49.LinearWheelTile.excludes_block 93287 65536 [r17, r19, r23, r29, r31, r37, r41, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r131, r149, r157, r163, r167, r173, r179, r191, r193, r197, r223, r281, r449, r797] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_7 : Excludes 158823 224359 :=
  W49.LinearWheelTile.excludes_block 158823 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r139, r149, r181, r193, r199, r227, r271, r431] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_8 : Excludes 224359 277501 :=
  W49.LinearWheelTile.excludes_block 224359 53142 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r109, r113, r127, r137, r157, r167, r173, r193, r241, r251, r257, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_9 : Excludes 277501 343037 :=
  W49.LinearWheelTile.excludes_block 277501 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r131, r137, r139, r149, r151, r157, r173, r179, r191, r251, r269, r461, r787, r7459] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_10 : Excludes 343037 408573 :=
  W49.LinearWheelTile.excludes_block 343037 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r101, r103, r107, r109, r127, r131, r137, r163, r167, r173, r181, r193, r197, r211, r251, r293, r359, r373] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_11 : Excludes 408573 474109 :=
  W49.LinearWheelTile.excludes_block 408573 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r139, r157, r163, r179, r197, r227, r257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_12 : Excludes 474109 539645 :=
  W49.LinearWheelTile.excludes_block 474109 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r127, r131, r139, r149, r157, r179, r233, r241, r257, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_13 : Excludes 539645 605181 :=
  W49.LinearWheelTile.excludes_block 539645 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r113, r127, r137, r139, r149, r173, r179, r191, r193, r331, r373, r857] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_14 : Excludes 605181 670717 :=
  W49.LinearWheelTile.excludes_block 605181 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r137, r149, r151, r157, r163, r167, r173, r179, r191, r281, r467, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_15 : Excludes 670717 736253 :=
  W49.LinearWheelTile.excludes_block 670717 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r163, r199, r211, r241, r409, r431, r449] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_16 : Excludes 736253 801789 :=
  W49.LinearWheelTile.excludes_block 736253 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r101, r103, r107, r113, r131, r137, r149, r151, r157, r179, r193, r197, r211, r239, r241, r283, r349, r383, r509] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_17 : Excludes 801789 867325 :=
  W49.LinearWheelTile.excludes_block 801789 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r131, r137, r139, r151, r157, r197, r211, r241, r257, r599] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_18 : Excludes 867325 932861 :=
  W49.LinearWheelTile.excludes_block 867325 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r79, r83, r89, r97, r101, r103, r107, r113, r131, r137, r139, r149, r151, r157, r163, r167, r191, r257, r269, r359, r443, r607, r1091] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_19 : Excludes 932861 998397 :=
  W49.LinearWheelTile.excludes_block 932861 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r151, r157, r163, r199, r229, r281, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_20 : Excludes 998397 1063933 :=
  W49.LinearWheelTile.excludes_block 998397 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r127, r137, r139, r151, r157, r163, r173, r179, r193, r229, r257, r293, r307, r337] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_21 : Excludes 1063933 1129469 :=
  W49.LinearWheelTile.excludes_block 1063933 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r103, r107, r109, r113, r127, r131, r137, r149, r157, r163, r167, r179, r191, r197, r239, r281, r383, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_22 : Excludes 1129469 1195005 :=
  W49.LinearWheelTile.excludes_block 1129469 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r139, r149, r157, r163, r179, r181, r199, r241, r263] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_23 : Excludes 1195005 1260541 :=
  W49.LinearWheelTile.excludes_block 1195005 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r127, r131, r137, r151, r173, r179, r199, r233, r257, r263, r269, r337, r601] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_24 : Excludes 1260541 1326077 :=
  W49.LinearWheelTile.excludes_block 1260541 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r139, r157, r163, r173, r191, r197, r223] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_25 : Excludes 1326077 1391613 :=
  W49.LinearWheelTile.excludes_block 1326077 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r139, r149, r151, r251, r257, r353, r599] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_26 : Excludes 1391613 1457149 :=
  W49.LinearWheelTile.excludes_block 1391613 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r127, r131, r137, r139, r149, r151, r163, r191, r227, r443, r499, r547] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_27 : Excludes 1457149 1522685 :=
  W49.LinearWheelTile.excludes_block 1457149 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r113, r127, r131, r137, r151, r157, r197, r199, r211, r227, r233, r337, r389] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_28 : Excludes 1522685 1588221 :=
  W49.LinearWheelTile.excludes_block 1522685 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r139, r179, r191, r197, r283, r499, r1063] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_29 : Excludes 1588221 1653757 :=
  W49.LinearWheelTile.excludes_block 1588221 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r137, r149, r151, r163, r167, r193, r227, r373, r773] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_30 : Excludes 1653757 1719293 :=
  W49.LinearWheelTile.excludes_block 1653757 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r137, r149, r167, r181, r229, r311, r349, r1423] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_31 : Excludes 1719293 1784829 :=
  W49.LinearWheelTile.excludes_block 1719293 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r131, r137, r139, r149, r151, r157, r163, r167, r173, r223, r229, r239, r281, r313, r337, r941] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_32 : Excludes 1784829 1850365 :=
  W49.LinearWheelTile.excludes_block 1784829 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r101, r103, r107, r113, r131, r137, r139, r149, r151, r163, r167, r173, r197, r199, r211, r227, r229, r241] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_33 : Excludes 1850365 1915901 :=
  W49.LinearWheelTile.excludes_block 1850365 65536 [r17, r19, r23, r29, r31, r37, r41, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r109, r113, r127, r131, r137, r139, r149, r163, r197, r233, r269, r311, r347, r409, r419, r431, r587] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_34 : Excludes 1915901 1981437 :=
  W49.LinearWheelTile.excludes_block 1915901 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r137, r139, r151, r167, r181, r199, r241, r257, r263, r269, r293, r337, r443, r563, r659, r5531] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_35 : Excludes 1981437 2046973 :=
  W49.LinearWheelTile.excludes_block 1981437 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r139, r149, r151, r167, r179, r257, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_36 : Excludes 2046973 2112509 :=
  W49.LinearWheelTile.excludes_block 2046973 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r131, r137, r149, r151, r157, r163, r173, r179, r191, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_37 : Excludes 2112509 2178045 :=
  W49.LinearWheelTile.excludes_block 2112509 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r71, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r173, r179, r211, r229, r251, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_38 : Excludes 2178045 2243581 :=
  W49.LinearWheelTile.excludes_block 2178045 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r127, r137, r149, r151, r157, r173, r179, r191, r251, r311, r373, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_39 : Excludes 2243581 2309117 :=
  W49.LinearWheelTile.excludes_block 2243581 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r113, r127, r131, r149, r151, r157, r163, r167, r197, r199, r211, r239, r281, r337, r863] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_40 : Excludes 2309117 2374653 :=
  W49.LinearWheelTile.excludes_block 2309117 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r97, r101, r103, r107, r113, r149, r157, r179, r191, r193, r197, r199, r211, r233, r251, r263, r281] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_41 : Excludes 2374653 2440189 :=
  W49.LinearWheelTile.excludes_block 2374653 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r137, r149, r157, r163, r181, r193, r199, r211, r223, r233, r257, r263, r347, r379, r853] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_42 : Excludes 2440189 2505725 :=
  W49.LinearWheelTile.excludes_block 2440189 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r103, r107, r109, r113, r127, r139, r149, r163, r181, r191, r197, r199, r211, r223, r229, r233, r431, r523] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_43 : Excludes 2505725 2571261 :=
  W49.LinearWheelTile.excludes_block 2505725 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r137, r151, r163, r179, r181, r211, r223, r277, r283, r331] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_44 : Excludes 2571261 2636797 :=
  W49.LinearWheelTile.excludes_block 2571261 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r101, r103, r107, r127, r131, r139, r149, r151, r157, r173, r211, r241, r277, r281, r503, r557, r587] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_45 : Excludes 2636797 2702333 :=
  W49.LinearWheelTile.excludes_block 2636797 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r137, r139, r149, r167, r181, r191, r199, r211, r223, r1543] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_46 : Excludes 2702333 2767869 :=
  W49.LinearWheelTile.excludes_block 2702333 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r127, r137, r149, r151, r157, r173, r257, r283, r353, r503, r541, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_47 : Excludes 2767869 2775003 :=
  W49.LinearWheelTile.excludes_block 2767869 7134 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r113, r199] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_48 : Excludes 2775003 2840539 :=
  W49.LinearWheelTile.excludes_block 2775003 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r97, r101, r113, r127, r131, r139, r151, r163, r179, r197, r199, r211, r229, r397, r487, r677] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_49 : Excludes 2840539 2906075 :=
  W49.LinearWheelTile.excludes_block 2840539 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r139, r173, r179, r181, r193, r233, r241, r277, r281, r317, r421, r499] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_50 : Excludes 2906075 2971611 :=
  W49.LinearWheelTile.excludes_block 2906075 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r109, r127, r139, r157, r163, r167, r181, r239, r241, r263, r277, r293, r397, r421, r619] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_51 : Excludes 2971611 3037147 :=
  W49.LinearWheelTile.excludes_block 2971611 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r97, r101, r107, r109, r113, r127, r131, r137, r139, r149, r163, r191, r199, r227, r251, r313, r383, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_52 : Excludes 3037147 3102683 :=
  W49.LinearWheelTile.excludes_block 3037147 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r151, r157, r193, r197, r227, r239, r241, r673] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_53 : Excludes 3102683 3168219 :=
  W49.LinearWheelTile.excludes_block 3102683 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r139, r163, r191, r193, r211, r229, r401, r419] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_54 : Excludes 3168219 3233755 :=
  W49.LinearWheelTile.excludes_block 3168219 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r97, r103, r107, r109, r113, r127, r137, r139, r163, r173, r191, r193, r197, r199, r239, r241, r311, r349, r601, r1063] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_55 : Excludes 3233755 3299291 :=
  W49.LinearWheelTile.excludes_block 3233755 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r139, r151, r157, r163, r167, r263, r277, r313, r331, r359] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_56 : Excludes 3299291 3364827 :=
  W49.LinearWheelTile.excludes_block 3299291 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r157, r191, r211, r223, r233, r263, r421, r509, r571, r593] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_57 : Excludes 3364827 3430363 :=
  W49.LinearWheelTile.excludes_block 3364827 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r131, r137, r139, r173, r193, r197, r227, r263, r283, r347, r383, r419, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_58 : Excludes 3430363 3495899 :=
  W49.LinearWheelTile.excludes_block 3430363 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r137, r139, r149, r151, r163, r179, r181, r211, r223, r271, r307, r317, r337, r457, r673] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_59 : Excludes 3495899 3561435 :=
  W49.LinearWheelTile.excludes_block 3495899 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r97, r101, r103, r107, r109, r113, r131, r139, r149, r167, r179, r211, r227, r229, r241, r271] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_60 : Excludes 3561435 3626971 :=
  W49.LinearWheelTile.excludes_block 3561435 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r131, r137, r139, r163, r173, r179, r193, r211, r227, r269, r293, r367, r433, r547, r1297] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_61 : Excludes 3626971 3692507 :=
  W49.LinearWheelTile.excludes_block 3626971 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r157, r167, r191, r193, r227, r241, r257, r263, r421, r431, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_62 : Excludes 3692507 3758043 :=
  W49.LinearWheelTile.excludes_block 3692507 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r163, r173, r179, r239, r257, r269, r281, r337, r347, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_63 : Excludes 3758043 3823579 :=
  W49.LinearWheelTile.excludes_block 3758043 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r127, r137, r149, r157, r167, r179, r197, r211, r241, r277, r281, r307, r353, r367] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_64 : Excludes 3823579 3889115 :=
  W49.LinearWheelTile.excludes_block 3823579 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r127, r131, r137, r151, r157, r181, r193, r199, r211, r233, r251, r307, r613] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_65 : Excludes 3889115 3954651 :=
  W49.LinearWheelTile.excludes_block 3889115 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r149, r157, r173, r193, r223, r229, r239, r461, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_66 : Excludes 3954651 4020187 :=
  W49.LinearWheelTile.excludes_block 3954651 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r103, r107, r109, r113, r131, r139, r163, r167, r191, r193, r197, r223, r233, r263, r277, r313, r389, r419, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_67 : Excludes 4020187 4085723 :=
  W49.LinearWheelTile.excludes_block 4020187 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r181, r197, r211, r251, r257, r271, r277, r347, r421, r1069] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_68 : Excludes 4085723 4151259 :=
  W49.LinearWheelTile.excludes_block 4085723 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r113, r137, r139, r157, r163, r181, r199, r229, r239, r269, r271, r389, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_69 : Excludes 4151259 4216795 :=
  W49.LinearWheelTile.excludes_block 4151259 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r137, r139, r151, r157, r163, r173, r179, r229, r239, r241, r283, r307, r379] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_70 : Excludes 4216795 4282331 :=
  W49.LinearWheelTile.excludes_block 4216795 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r131, r139, r157, r163, r167, r173, r197, r199, r211, r263, r313, r409, r1031] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_71 : Excludes 4282331 4347867 :=
  W49.LinearWheelTile.excludes_block 4282331 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r127, r131, r149, r163, r167, r173, r191, r223, r251, r431, r661] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_72 : Excludes 4347867 4413403 :=
  W49.LinearWheelTile.excludes_block 4347867 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r109, r113, r127, r137, r139, r157, r163, r167, r193, r233, r239, r313, r353, r373] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_73 : Excludes 4413403 4478939 :=
  W49.LinearWheelTile.excludes_block 4413403 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r127, r131, r139, r149, r151, r157, r163, r167, r269, r271, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_74 : Excludes 4478939 4544475 :=
  W49.LinearWheelTile.excludes_block 4478939 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r149, r151, r157, r181, r197, r227, r239, r257, r281, r661] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_75 : Excludes 4544475 4610011 :=
  W49.LinearWheelTile.excludes_block 4544475 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r127, r131, r139, r149, r157, r191, r233, r311, r419, r491, r727, r4919] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_76 : Excludes 4610011 4675547 :=
  W49.LinearWheelTile.excludes_block 4610011 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r113, r127, r131, r139, r151, r157, r173, r179, r181, r191, r199, r227, r229, r233, r307] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_77 : Excludes 4675547 4741083 :=
  W49.LinearWheelTile.excludes_block 4675547 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r113, r137, r149, r167, r191, r193, r211, r223, r277, r293, r313, r331, r337, r653] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_78 : Excludes 4741083 4806619 :=
  W49.LinearWheelTile.excludes_block 4741083 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r97, r101, r107, r109, r113, r127, r137, r149, r173, r179, r191, r197, r239, r269, r311, r503] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_79 : Excludes 4806619 4872155 :=
  W49.LinearWheelTile.excludes_block 4806619 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r107, r109, r127, r137, r139, r149, r157, r179, r197, r277, r283, r797] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_80 : Excludes 4872155 4937691 :=
  W49.LinearWheelTile.excludes_block 4872155 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r127, r131, r137, r139, r151, r157, r163, r179, r199, r211, r227, r277, r349, r421] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_81 : Excludes 4937691 5003227 :=
  W49.LinearWheelTile.excludes_block 4937691 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r151, r173, r179, r181, r191, r211, r263, r269, r421] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_82 : Excludes 5003227 5068763 :=
  W49.LinearWheelTile.excludes_block 5003227 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r137, r149, r151, r157, r163, r173, r211, r223, r233, r263, r277] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_83 : Excludes 5068763 5134299 :=
  W49.LinearWheelTile.excludes_block 5068763 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r137, r139, r149, r173, r181, r191, r211, r233, r313, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_84 : Excludes 5134299 5199835 :=
  W49.LinearWheelTile.excludes_block 5134299 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r83, r89, r97, r103, r107, r113, r127, r131, r137, r149, r167, r181, r199, r227, r239, r373, r463, r673] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_85 : Excludes 5199835 5265371 :=
  W49.LinearWheelTile.excludes_block 5199835 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r127, r131, r163, r173, r179, r197, r211, r263, r269, r311, r313, r331, r349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_86 : Excludes 5265371 5330907 :=
  W49.LinearWheelTile.excludes_block 5265371 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r157, r163, r167, r173, r263, r277, r349, r353, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_87 : Excludes 5330907 5396443 :=
  W49.LinearWheelTile.excludes_block 5330907 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r139, r157, r163, r181, r191, r193, r229, r233, r317, r359, r439, r1471] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_88 : Excludes 5396443 5461979 :=
  W49.LinearWheelTile.excludes_block 5396443 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r149, r179, r193, r211, r223, r229, r277, r307, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_89 : Excludes 5461979 5527515 :=
  W49.LinearWheelTile.excludes_block 5461979 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r127, r137, r139, r163, r167, r173, r179, r181, r197, r353, r467, r541, r2803] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_90 : Excludes 5527515 5593051 :=
  W49.LinearWheelTile.excludes_block 5527515 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r107, r109, r113, r131, r137, r151, r163, r191, r211, r229, r233, r239, r293, r409, r523, r919] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_91 : Excludes 5593051 5658587 :=
  W49.LinearWheelTile.excludes_block 5593051 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r83, r89, r97, r103, r107, r113, r127, r131, r137, r139, r149, r157, r163, r167, r173, r191, r227, r269, r283, r317, r373, r419, r599, r821, r967, r1013] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_92 : Excludes 5658587 5724123 :=
  W49.LinearWheelTile.excludes_block 5658587 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r131, r137, r139, r149, r151, r163, r167, r211, r229, r239, r269, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_93 : Excludes 5724123 5789659 :=
  W49.LinearWheelTile.excludes_block 5724123 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r101, r107, r109, r113, r127, r131, r139, r157, r163, r167, r199, r229, r233, r271, r311, r317, r389, r409, r443, r457] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_94 : Excludes 5789659 5855195 :=
  W49.LinearWheelTile.excludes_block 5789659 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r127, r131, r149, r193, r197, r223, r227, r241, r281, r311, r331, r557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_95 : Excludes 5855195 5920731 :=
  W49.LinearWheelTile.excludes_block 5855195 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r127, r131, r137, r139, r149, r157, r167, r193, r197, r199, r241, r251] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_96 : Excludes 5920731 5986267 :=
  W49.LinearWheelTile.excludes_block 5920731 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r109, r113, r131, r137, r139, r149, r151, r157, r167, r191, r199, r239, r263, r293, r331, r421, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_97 : Excludes 5986267 6051803 :=
  W49.LinearWheelTile.excludes_block 5986267 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r151, r157, r179, r211, r283, r313, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_98 : Excludes 6051803 6117339 :=
  W49.LinearWheelTile.excludes_block 6051803 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r137, r139, r149, r157, r163, r191, r233, r263, r389, r613] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_99 : Excludes 6117339 6182875 :=
  W49.LinearWheelTile.excludes_block 6117339 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r101, r103, r107, r109, r113, r131, r149, r151, r157, r163, r167, r173, r197, r199, r641] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_100 : Excludes 6182875 6248411 :=
  W49.LinearWheelTile.excludes_block 6182875 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r127, r139, r149, r151, r157, r173, r179, r199, r227, r233, r251, r379, r461, r487] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_101 : Excludes 6248411 6313947 :=
  W49.LinearWheelTile.excludes_block 6248411 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r107, r109, r113, r127, r131, r137, r151, r157, r167, r193, r211, r229, r251] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_102 : Excludes 6313947 6379483 :=
  W49.LinearWheelTile.excludes_block 6313947 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r137, r151, r163, r173, r181, r241, r263, r271, r307, r491, r647] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_103 : Excludes 6379483 6445019 :=
  W49.LinearWheelTile.excludes_block 6379483 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r131, r137, r139, r149, r151, r157, r163, r179, r193, r239, r311, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_104 : Excludes 6445019 6510555 :=
  W49.LinearWheelTile.excludes_block 6445019 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r113, r131, r137, r139, r149, r151, r157, r181, r191, r227, r241, r389, r521, r919] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_105 : Excludes 6510555 6576091 :=
  W49.LinearWheelTile.excludes_block 6510555 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r137, r167, r173, r193, r211, r239, r251, r271, r313, r331] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_106 : Excludes 6576091 6641627 :=
  W49.LinearWheelTile.excludes_block 6576091 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r131, r149, r151, r163, r173, r181, r233, r241, r349, r431, r691] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_107 : Excludes 6641627 6707163 :=
  W49.LinearWheelTile.excludes_block 6641627 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r131, r149, r163, r167, r173, r179, r181, r197, r241, r251, r331, r349, r521, r547] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_108 : Excludes 6707163 6772699 :=
  W49.LinearWheelTile.excludes_block 6707163 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r131, r137, r149, r163, r179, r229, r293, r311, r349, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_109 : Excludes 6772699 6838235 :=
  W49.LinearWheelTile.excludes_block 6772699 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r149, r163, r167, r179, r197, r229, r263, r269, r277, r281, r307] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_110 : Excludes 6838235 6903771 :=
  W49.LinearWheelTile.excludes_block 6838235 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r131, r139, r173, r179, r181, r191, r199, r271, r293, r353, r359, r433, r719] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_111 : Excludes 6903771 6969307 :=
  W49.LinearWheelTile.excludes_block 6903771 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r79, r83, r89, r97, r101, r103, r109, r113, r127, r139, r149, r157, r179, r211, r227, r241, r263, r269, r313, r523, r2003] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_112 : Excludes 6969307 7034843 :=
  W49.LinearWheelTile.excludes_block 6969307 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r173, r179, r181, r199, r233, r241, r263, r277, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_113 : Excludes 7034843 7100379 :=
  W49.LinearWheelTile.excludes_block 7034843 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r157, r181, r193, r211, r227, r229, r307, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_114 : Excludes 7100379 7165915 :=
  W49.LinearWheelTile.excludes_block 7100379 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r127, r131, r149, r179, r181, r191, r193, r197, r211, r241, r283, r701, r2029] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_115 : Excludes 7165915 7231451 :=
  W49.LinearWheelTile.excludes_block 7165915 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r137, r149, r151, r157, r163, r173, r211, r227, r239, r269, r281, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_116 : Excludes 7231451 7296987 :=
  W49.LinearWheelTile.excludes_block 7231451 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r109, r113, r127, r137, r139, r149, r151, r173, r193, r197, r223, r269, r281, r631] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_117 : Excludes 7296987 7362523 :=
  W49.LinearWheelTile.excludes_block 7296987 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r127, r139, r149, r157, r181, r197, r199, r229, r257, r283, r331, r601, r1187] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_118 : Excludes 7362523 7428059 :=
  W49.LinearWheelTile.excludes_block 7362523 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r149, r151, r157, r163, r167, r191, r233, r257, r307, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_119 : Excludes 7428059 7493595 :=
  W49.LinearWheelTile.excludes_block 7428059 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r109, r113, r127, r137, r139, r149, r157, r163, r173, r229, r281, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_120 : Excludes 7493595 7559131 :=
  W49.LinearWheelTile.excludes_block 7493595 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r139, r151, r167, r179, r193, r233, r239, r269, r383, r461, r2293] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_121 : Excludes 7559131 7624667 :=
  W49.LinearWheelTile.excludes_block 7559131 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r89, r97, r101, r103, r109, r113, r127, r131, r139, r149, r151, r157, r167, r199, r227, r271, r337, r431, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_122 : Excludes 7624667 7690203 :=
  W49.LinearWheelTile.excludes_block 7624667 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r137, r139, r151, r163, r197, r199, r227, r229, r239, r307, r1381, r2003] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_123 : Excludes 7690203 7755739 :=
  W49.LinearWheelTile.excludes_block 7690203 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r139, r149, r151, r163, r167, r181, r193, r223, r227, r307, r379, r1217, r18973] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_124 : Excludes 7755739 7821275 :=
  W49.LinearWheelTile.excludes_block 7755739 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r107, r109, r127, r131, r139, r149, r151, r167, r191, r193, r197, r199, r241] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_125 : Excludes 7821275 7886811 :=
  W49.LinearWheelTile.excludes_block 7821275 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r149, r151, r157, r163, r173, r191, r197, r211, r227, r229, r239, r353, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_126 : Excludes 7886811 7952347 :=
  W49.LinearWheelTile.excludes_block 7886811 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r113, r127, r131, r139, r157, r173, r179, r199, r223, r229, r281, r283, r331, r337, r349, r389] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_127 : Excludes 7952347 8017883 :=
  W49.LinearWheelTile.excludes_block 7952347 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r139, r151, r163, r179, r191, r197, r269, r283, r311] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_128 : Excludes 8017883 8083419 :=
  W49.LinearWheelTile.excludes_block 8017883 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r131, r149, r151, r167, r173, r193, r199, r227, r263, r401, r467] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_129 : Excludes 8083419 8148955 :=
  W49.LinearWheelTile.excludes_block 8083419 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r127, r131, r137, r149, r151, r157, r163, r167, r197, r223, r227, r239, r257, r311, r347, r881] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_130 : Excludes 8148955 8214491 :=
  W49.LinearWheelTile.excludes_block 8148955 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r167, r173, r179, r191, r227, r239, r251, r307, r347, r1033, r1433, r1693] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_131 : Excludes 8214491 8280027 :=
  W49.LinearWheelTile.excludes_block 8214491 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r149, r157, r163, r173, r223, r263, r431, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_132 : Excludes 8280027 8345563 :=
  W49.LinearWheelTile.excludes_block 8280027 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r109, r131, r139, r149, r151, r157, r163, r167, r173, r179, r251, r271, r277, r313, r499] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_133 : Excludes 8345563 8411099 :=
  W49.LinearWheelTile.excludes_block 8345563 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r131, r139, r149, r157, r163, r179, r193, r223, r257, r277, r307, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_134 : Excludes 8411099 8476635 :=
  W49.LinearWheelTile.excludes_block 8411099 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r137, r163, r167, r223, r251, r277, r307, r439, r523, r677] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_135 : Excludes 8476635 8542171 :=
  W49.LinearWheelTile.excludes_block 8476635 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r137, r139, r151, r157, r163, r167, r181, r211, r257, r269, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_136 : Excludes 8542171 8607707 :=
  W49.LinearWheelTile.excludes_block 8542171 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r137, r149, r157, r191, r193, r199, r211, r227, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_137 : Excludes 8607707 8673243 :=
  W49.LinearWheelTile.excludes_block 8607707 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r127, r131, r137, r149, r151, r163, r173, r179, r191, r223, r227, r241, r367, r419, r683, r1187] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_138 : Excludes 8673243 8738779 :=
  W49.LinearWheelTile.excludes_block 8673243 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r127, r139, r149, r151, r167, r173, r179, r193, r199, r257, r263, r269, r491, r3257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_139 : Excludes 8738779 8804315 :=
  W49.LinearWheelTile.excludes_block 8738779 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r113, r127, r131, r139, r149, r157, r163, r181, r193, r223, r337, r409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_140 : Excludes 8804315 8869851 :=
  W49.LinearWheelTile.excludes_block 8804315 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r109, r127, r137, r139, r149, r167, r173, r181, r191, r193, r227, r229, r367, r1249] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_141 : Excludes 8869851 8935387 :=
  W49.LinearWheelTile.excludes_block 8869851 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r131, r137, r139, r151, r163, r167, r173, r271, r293] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_142 : Excludes 8935387 9000923 :=
  W49.LinearWheelTile.excludes_block 8935387 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r137, r139, r149, r151, r157, r163, r173, r179, r211, r229] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_143 : Excludes 9000923 9066459 :=
  W49.LinearWheelTile.excludes_block 9000923 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r139, r151, r157, r163, r167, r173, r181, r197, r233, r269, r1663] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_144 : Excludes 9066459 9131995 :=
  W49.LinearWheelTile.excludes_block 9066459 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r151, r157, r163, r167, r173, r179, r257, r307, r337, r349, r373, r599, r647, r887] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_145 : Excludes 9131995 9197531 :=
  W49.LinearWheelTile.excludes_block 9131995 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r157, r163, r179, r197, r199, r359, r547, r1291] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_146 : Excludes 9197531 9263067 :=
  W49.LinearWheelTile.excludes_block 9197531 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r107, r109, r113, r131, r137, r149, r151, r163, r179, r193, r197, r199, r223, r229, r251, r277, r307] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_147 : Excludes 9263067 9328603 :=
  W49.LinearWheelTile.excludes_block 9263067 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r137, r139, r149, r179, r199, r211, r223, r241, r263, r293, r367, r373, r457, r593, r809, r1409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_148 : Excludes 9328603 9394139 :=
  W49.LinearWheelTile.excludes_block 9328603 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r127, r131, r149, r199, r233, r263, r317, r353, r457, r463, r613] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_149 : Excludes 9394139 9459675 :=
  W49.LinearWheelTile.excludes_block 9394139 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r103, r107, r109, r113, r127, r137, r149, r151, r163, r167, r223, r241, r263, r271, r313, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_150 : Excludes 9459675 9525211 :=
  W49.LinearWheelTile.excludes_block 9459675 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r139, r149, r151, r157, r173, r179, r181, r197, r257, r619, r691] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_151 : Excludes 9525211 9590747 :=
  W49.LinearWheelTile.excludes_block 9525211 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r101, r103, r107, r109, r127, r137, r139, r151, r163, r181, r211, r223, r239, r241, r263, r359] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_152 : Excludes 9590747 9656283 :=
  W49.LinearWheelTile.excludes_block 9590747 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r137, r139, r149, r157, r163, r193, r197, r223, r233, r251, r337, r359, r461, r641, r673, r881] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_153 : Excludes 9656283 9721819 :=
  W49.LinearWheelTile.excludes_block 9656283 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r127, r131, r139, r149, r151, r157, r163, r179, r199, r311, r457, r977] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_154 : Excludes 9721819 9787355 :=
  W49.LinearWheelTile.excludes_block 9721819 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r131, r149, r167, r181, r191, r233, r269, r271, r283, r313, r563, r853, r31891] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_155 : Excludes 9787355 9852891 :=
  W49.LinearWheelTile.excludes_block 9787355 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r151, r181, r197, r227, r229, r239, r257, r311, r409, r461] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_156 : Excludes 9852891 9918427 :=
  W49.LinearWheelTile.excludes_block 9852891 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r97, r103, r107, r127, r137, r139, r149, r151, r157, r167, r173, r193, r229, r233, r281, r397, r409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_157 : Excludes 9918427 9983963 :=
  W49.LinearWheelTile.excludes_block 9918427 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r137, r151, r157, r163, r167, r179, r181, r193, r241, r307, r521, r811, r1367, r1429] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_158 : Excludes 9983963 10049499 :=
  W49.LinearWheelTile.excludes_block 9983963 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r127, r139, r151, r167, r179, r191, r199, r211, r229, r317, r367, r3259] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_159 : Excludes 10049499 10115035 :=
  W49.LinearWheelTile.excludes_block 10049499 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r137, r157, r173, r179, r191, r193, r233, r241, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_160 : Excludes 10115035 10180571 :=
  W49.LinearWheelTile.excludes_block 10115035 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r139, r149, r157, r163, r181, r191, r199, r233, r367, r557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_161 : Excludes 10180571 10246107 :=
  W49.LinearWheelTile.excludes_block 10180571 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r131, r137, r149, r157, r167, r179, r191, r193, r233, r283, r673] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_162 : Excludes 10246107 10311643 :=
  W49.LinearWheelTile.excludes_block 10246107 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r127, r131, r151, r163, r167, r181, r193, r199, r233, r409, r853] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_163 : Excludes 10311643 10377179 :=
  W49.LinearWheelTile.excludes_block 10311643 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r113, r151, r157, r163, r179, r181, r211, r227, r239, r263, r293, r317, r347, r409, r461] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_164 : Excludes 10377179 10442715 :=
  W49.LinearWheelTile.excludes_block 10377179 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r113, r127, r137, r151, r167, r173, r191, r197, r241, r263, r593] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_165 : Excludes 10442715 10508251 :=
  W49.LinearWheelTile.excludes_block 10442715 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r137, r139, r149, r151, r157, r167, r173, r223, r227, r251, r257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_166 : Excludes 10508251 10573787 :=
  W49.LinearWheelTile.excludes_block 10508251 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r151, r157, r179, r211, r223, r227, r389, r491, r1091] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_167 : Excludes 10573787 10639323 :=
  W49.LinearWheelTile.excludes_block 10573787 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r113, r127, r131, r137, r149, r151, r167, r173, r197, r199, r229, r241, r251, r257, r271] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_168 : Excludes 10639323 10704859 :=
  W49.LinearWheelTile.excludes_block 10639323 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r101, r103, r107, r109, r113, r127, r131, r137, r151, r179, r193, r281, r359, r367, r419, r487] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_169 : Excludes 10704859 10770395 :=
  W49.LinearWheelTile.excludes_block 10704859 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r127, r139, r149, r151, r157, r167, r179, r227, r277, r281, r457, r563, r857] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_170 : Excludes 10770395 10835931 :=
  W49.LinearWheelTile.excludes_block 10770395 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r157, r199, r211, r227, r233, r487, r683] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_171 : Excludes 10835931 10901467 :=
  W49.LinearWheelTile.excludes_block 10835931 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r101, r103, r109, r113, r127, r131, r139, r149, r157, r163, r167, r179, r191, r193, r197, r277, r311, r547] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_172 : Excludes 10901467 10967003 :=
  W49.LinearWheelTile.excludes_block 10901467 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r131, r139, r149, r157, r163, r179, r199, r227, r263, r563] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_173 : Excludes 10967003 11032539 :=
  W49.LinearWheelTile.excludes_block 10967003 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r109, r113, r127, r137, r139, r157, r163, r193, r211, r251, r257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_174 : Excludes 11032539 11098075 :=
  W49.LinearWheelTile.excludes_block 11032539 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r137, r139, r149, r163, r181, r191, r233, r251, r277, r439] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_175 : Excludes 11098075 11163611 :=
  W49.LinearWheelTile.excludes_block 11098075 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r113, r127, r131, r139, r149, r157, r163, r211, r233, r241, r277] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_176 : Excludes 11163611 11229147 :=
  W49.LinearWheelTile.excludes_block 11163611 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r137, r139, r151, r163, r239, r251, r277, r311, r389, r491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_177 : Excludes 11229147 11294683 :=
  W49.LinearWheelTile.excludes_block 11229147 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r89, r97, r103, r107, r109, r113, r127, r131, r139, r157, r167, r173, r179, r181, r193, r199, r233, r269, r307, r353, r677, r2477] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_178 : Excludes 11294683 11360219 :=
  W49.LinearWheelTile.excludes_block 11294683 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r131, r137, r139, r151, r167, r181, r193, r211, r233, r307, r617] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_179 : Excludes 11360219 11425755 :=
  W49.LinearWheelTile.excludes_block 11360219 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r109, r127, r131, r137, r139, r151, r157, r163, r167, r181, r197, r211, r241, r251, r313, r347, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_180 : Excludes 11425755 11491291 :=
  W49.LinearWheelTile.excludes_block 11425755 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r113, r131, r139, r149, r167, r197, r199, r251, r293, r317, r349, r373, r929] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_181 : Excludes 11491291 11556827 :=
  W49.LinearWheelTile.excludes_block 11491291 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r151, r179, r193, r197, r199, r241, r283, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_182 : Excludes 11556827 11622363 :=
  W49.LinearWheelTile.excludes_block 11556827 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r107, r109, r127, r131, r137, r139, r149, r157, r167, r173, r191, r193, r199, r229, r337, r727, r953] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_183 : Excludes 11622363 11687899 :=
  W49.LinearWheelTile.excludes_block 11622363 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r113, r131, r137, r149, r151, r157, r173, r179, r181, r193, r263, r449, r509] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_184 : Excludes 11687899 11753435 :=
  W49.LinearWheelTile.excludes_block 11687899 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r107, r127, r131, r137, r151, r157, r163, r173, r179, r191, r197, r223, r271, r347, r433, r463] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_185 : Excludes 11753435 11818971 :=
  W49.LinearWheelTile.excludes_block 11753435 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r113, r137, r149, r151, r157, r163, r173, r227, r239, r307, r431, r1031] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_186 : Excludes 11818971 11884507 :=
  W49.LinearWheelTile.excludes_block 11818971 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r139, r149, r157, r173, r179, r197, r211, r227, r251] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_187 : Excludes 11884507 11950043 :=
  W49.LinearWheelTile.excludes_block 11884507 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r139, r151, r167, r191, r197, r227, r271, r283, r449, r461] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_188 : Excludes 11950043 12015579 :=
  W49.LinearWheelTile.excludes_block 11950043 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r149, r167, r179, r181, r199, r223, r239, r277, r421, r457] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_189 : Excludes 12015579 12081115 :=
  W49.LinearWheelTile.excludes_block 12015579 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r151, r167, r179, r197, r211, r251, r269, r271, r449, r9013] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_190 : Excludes 12081115 12146651 :=
  W49.LinearWheelTile.excludes_block 12081115 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r97, r101, r107, r113, r127, r131, r137, r151, r157, r163, r167, r179, r181, r193, r211, r269, r281, r349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_191 : Excludes 12146651 12212187 :=
  W49.LinearWheelTile.excludes_block 12146651 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r137, r151, r157, r163, r179, r191, r277, r307, r409, r463, r593] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_192 : Excludes 12212187 12277723 :=
  W49.LinearWheelTile.excludes_block 12212187 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r127, r149, r157, r179, r181, r199, r211, r223, r317, r461, r631, r733, r809, r971] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_193 : Excludes 12277723 12343259 :=
  W49.LinearWheelTile.excludes_block 12277723 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r149, r157, r163, r173, r191, r193, r229, r251, r257, r269, r277, r349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_194 : Excludes 12343259 12408795 :=
  W49.LinearWheelTile.excludes_block 12343259 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r113, r127, r137, r139, r149, r151, r157, r173, r179, r181, r191, r199] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_195 : Excludes 12408795 12474331 :=
  W49.LinearWheelTile.excludes_block 12408795 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r137, r139, r149, r151, r163, r197, r199, r239, r251, r307, r347, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_196 : Excludes 12474331 12539867 :=
  W49.LinearWheelTile.excludes_block 12474331 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r107, r109, r113, r127, r131, r149, r151, r157, r163, r181, r193, r197, r211, r239, r241, r263, r641, r751] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_197 : Excludes 12539867 12605403 :=
  W49.LinearWheelTile.excludes_block 12539867 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r149, r151, r167, r173, r181, r199] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_198 : Excludes 12605403 12670939 :=
  W49.LinearWheelTile.excludes_block 12605403 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r109, r113, r127, r131, r137, r139, r151, r173, r179, r181, r199, r211, r239, r251, r449] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_199 : Excludes 12670939 12736475 :=
  W49.LinearWheelTile.excludes_block 12670939 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r149, r157, r167, r193, r197, r199, r223, r251, r263, r281, r367, r659] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_200 : Excludes 12736475 12802011 :=
  W49.LinearWheelTile.excludes_block 12736475 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r131, r139, r151, r167, r293, r337, r439] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_201 : Excludes 12802011 12867547 :=
  W49.LinearWheelTile.excludes_block 12802011 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r101, r103, r109, r127, r131, r137, r139, r149, r157, r167, r173, r179, r263, r277, r431, r709] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_202 : Excludes 12867547 12933083 :=
  W49.LinearWheelTile.excludes_block 12867547 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r107, r109, r113, r127, r131, r163, r197, r223, r227, r229, r241, r353, r367, r421] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_203 : Excludes 12933083 12998619 :=
  W49.LinearWheelTile.excludes_block 12933083 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r137, r149, r157, r163, r181, r197, r233, r271] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_204 : Excludes 12998619 13064155 :=
  W49.LinearWheelTile.excludes_block 12998619 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r89, r97, r101, r103, r107, r131, r137, r139, r149, r157, r167, r173, r199, r211, r233, r257, r379, r389, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_205 : Excludes 13064155 13129691 :=
  W49.LinearWheelTile.excludes_block 13064155 65536 [r17, r19, r23, r29, r31, r37, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r151, r163, r179, r223, r233, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_206 : Excludes 13129691 13195227 :=
  W49.LinearWheelTile.excludes_block 13129691 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r149, r157, r163, r167, r211, r257, r271, r439, r487, r977] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_207 : Excludes 13195227 13260763 :=
  W49.LinearWheelTile.excludes_block 13195227 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r139, r149, r151, r157, r163, r167, r173, r199, r211, r227, r271, r431] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_208 : Excludes 13260763 13326299 :=
  W49.LinearWheelTile.excludes_block 13260763 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r139, r179, r181, r197, r277] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_209 : Excludes 13326299 13391835 :=
  W49.LinearWheelTile.excludes_block 13326299 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r149, r151, r157, r163, r173, r181, r193, r197, r199, r227, r233, r239, r269, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_210 : Excludes 13391835 13457371 :=
  W49.LinearWheelTile.excludes_block 13391835 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r137, r157, r167, r173, r179, r191, r197, r223, r227, r271, r601, r619, r659, r727] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_211 : Excludes 13457371 13522907 :=
  W49.LinearWheelTile.excludes_block 13457371 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r101, r107, r109, r113, r127, r151, r157, r163, r173, r191, r193, r197, r239, r281, r367, r601, r1231, r1319] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_212 : Excludes 13522907 13588443 :=
  W49.LinearWheelTile.excludes_block 13522907 65536 [r17, r19, r23, r29, r31, r37, r41, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r149, r151, r157, r167, r223, r439] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_213 : Excludes 13588443 13653979 :=
  W49.LinearWheelTile.excludes_block 13588443 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r127, r137, r149, r151, r163, r167, r179, r191, r193, r239, r317, r379, r1559] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_214 : Excludes 13653979 13719515 :=
  W49.LinearWheelTile.excludes_block 13653979 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r139, r149, r197, r199, r229, r257, r281, r307, r443] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_215 : Excludes 13719515 13785051 :=
  W49.LinearWheelTile.excludes_block 13719515 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r139, r157, r167, r181, r191, r199, r229, r233, r317, r443, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_216 : Excludes 13785051 13850587 :=
  W49.LinearWheelTile.excludes_block 13785051 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r137, r139, r167, r179, r181, r193, r269, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_217 : Excludes 13850587 13916123 :=
  W49.LinearWheelTile.excludes_block 13850587 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r97, r101, r103, r109, r113, r127, r139, r149, r157, r163, r197, r211, r257, r277, r523, r587] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_218 : Excludes 13916123 13981659 :=
  W49.LinearWheelTile.excludes_block 13916123 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r83, r101, r103, r109, r113, r127, r139, r149, r157, r163, r179, r181, r193, r197, r199, r227, r281, r313, r353, r367, r461] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_219 : Excludes 13981659 14047195 :=
  W49.LinearWheelTile.excludes_block 13981659 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r131, r139, r151, r163, r173, r181, r191, r199, r229, r277, r283, r317, r383, r503, r6553] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_220 : Excludes 14047195 14112731 :=
  W49.LinearWheelTile.excludes_block 14047195 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r103, r107, r109, r113, r137, r149, r151, r157, r167, r173, r179, r193, r229, r263, r281, r349, r383, r2207] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_221 : Excludes 14112731 14178267 :=
  W49.LinearWheelTile.excludes_block 14112731 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r131, r151, r163, r179, r193, r199, r251, r433, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_222 : Excludes 14178267 14243803 :=
  W49.LinearWheelTile.excludes_block 14178267 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r137, r139, r149, r167, r173, r191, r197, r257, r313, r499] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_223 : Excludes 14243803 14309339 :=
  W49.LinearWheelTile.excludes_block 14243803 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r131, r139, r151, r157, r173, r179, r181, r197, r257, r307, r313, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_224 : Excludes 14309339 14374875 :=
  W49.LinearWheelTile.excludes_block 14309339 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r127, r137, r151, r173, r211, r223, r229, r941, r1021, r1097, r2887] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_225 : Excludes 14374875 14440411 :=
  W49.LinearWheelTile.excludes_block 14374875 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r157, r173, r179, r181, r191, r257, r263, r337, r463, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_226 : Excludes 14440411 14505947 :=
  W49.LinearWheelTile.excludes_block 14440411 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r127, r139, r151, r223, r227, r233, r239, r271, r337, r347, r367, r379, r503, r521, r1493] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_227 : Excludes 14505947 14571483 :=
  W49.LinearWheelTile.excludes_block 14505947 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r127, r131, r137, r139, r149, r167, r181, r191, r199, r347, r461, r661, r761, r1279] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_228 : Excludes 14571483 14637019 :=
  W49.LinearWheelTile.excludes_block 14571483 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r109, r113, r127, r131, r137, r151, r157, r163, r179, r193, r311, r409, r487, r587, r1283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_229 : Excludes 14637019 14702555 :=
  W49.LinearWheelTile.excludes_block 14637019 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r107, r109, r113, r137, r139, r149, r151, r157, r163, r181, r191, r193, r197, r199, r349, r449, r571, r1093] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_230 : Excludes 14702555 14768091 :=
  W49.LinearWheelTile.excludes_block 14702555 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r107, r109, r127, r131, r149, r151, r163, r193, r223, r227, r233, r239, r311, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_231 : Excludes 14768091 14833627 :=
  W49.LinearWheelTile.excludes_block 14768091 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r137, r139, r149, r151, r167, r173, r191, r193, r227, r421] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_232 : Excludes 14833627 14899163 :=
  W49.LinearWheelTile.excludes_block 14833627 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r139, r149, r163, r173, r179, r191, r193, r223, r271, r293, r347, r349, r677, r2063] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_233 : Excludes 14899163 14964699 :=
  W49.LinearWheelTile.excludes_block 14899163 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r139, r151, r163, r211, r239, r283, r293] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_234 : Excludes 14964699 15030235 :=
  W49.LinearWheelTile.excludes_block 14964699 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r127, r131, r151, r163, r167, r173, r199, r223, r241, r263, r307, r2837] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_235 : Excludes 15030235 15095771 :=
  W49.LinearWheelTile.excludes_block 15030235 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r107, r109, r113, r127, r131, r137, r149, r151, r157, r167, r197, r199, r211, r331, r353, r797] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_236 : Excludes 15095771 15161307 :=
  W49.LinearWheelTile.excludes_block 15095771 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r163, r167, r179, r191, r233, r263, r449, r571, r3433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_237 : Excludes 15161307 15226843 :=
  W49.LinearWheelTile.excludes_block 15161307 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r109, r113, r127, r131, r137, r149, r163, r173, r179, r181, r211, r227, r257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_238 : Excludes 15226843 15292379 :=
  W49.LinearWheelTile.excludes_block 15226843 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r137, r139, r167, r181, r197, r293, r431, r449, r521, r8719] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_239 : Excludes 15292379 15357915 :=
  W49.LinearWheelTile.excludes_block 15292379 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r103, r109, r113, r127, r137, r149, r163, r173, r191, r197, r199, r233, r251, r347, r389, r1217] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_240 : Excludes 15357915 15423451 :=
  W49.LinearWheelTile.excludes_block 15357915 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r149, r151, r163, r167, r181, r211, r281, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_241 : Excludes 15423451 15488987 :=
  W49.LinearWheelTile.excludes_block 15423451 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r137, r139, r157, r163, r167, r211, r223, r227, r269, r401, r467, r653] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_242 : Excludes 15488987 15554523 :=
  W49.LinearWheelTile.excludes_block 15488987 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r151, r163, r173, r191, r193, r197, r211] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_243 : Excludes 15554523 15620059 :=
  W49.LinearWheelTile.excludes_block 15554523 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r127, r131, r139, r149, r157, r163, r167, r179, r181, r191, r197, r229, r1009] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_244 : Excludes 15620059 15685595 :=
  W49.LinearWheelTile.excludes_block 15620059 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r107, r113, r139, r149, r151, r163, r167, r179, r197, r211, r227, r239, r439] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_245 : Excludes 15685595 15751131 :=
  W49.LinearWheelTile.excludes_block 15685595 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r113, r127, r131, r137, r139, r167, r179, r181, r193, r227, r241, r257, r277, r367] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_246 : Excludes 15751131 15816667 :=
  W49.LinearWheelTile.excludes_block 15751131 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r179, r199, r211, r223, r257, r271, r277, r347, r383, r439, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_247 : Excludes 15816667 15882203 :=
  W49.LinearWheelTile.excludes_block 15816667 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r137, r151, r157, r173, r179, r181, r199, r223, r263, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_248 : Excludes 15882203 15947739 :=
  W49.LinearWheelTile.excludes_block 15882203 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r131, r139, r151, r157, r229, r233, r239, r269, r283, r397, r1009] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_249 : Excludes 15947739 16013275 :=
  W49.LinearWheelTile.excludes_block 15947739 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r113, r127, r131, r137, r139, r151, r157, r163, r167, r173, r197, r229, r673, r857] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_250 : Excludes 16013275 16078811 :=
  W49.LinearWheelTile.excludes_block 16013275 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r109, r113, r127, r137, r151, r157, r173, r181, r191, r193, r199, r227, r229, r241, r349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_251 : Excludes 16078811 16144347 :=
  W49.LinearWheelTile.excludes_block 16078811 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r101, r107, r109, r127, r131, r139, r151, r157, r163, r193, r211, r227, r239, r257, r463] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_252 : Excludes 16144347 16209883 :=
  W49.LinearWheelTile.excludes_block 16144347 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r137, r163, r179, r181, r191, r193, r311, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_253 : Excludes 16209883 16275419 :=
  W49.LinearWheelTile.excludes_block 16209883 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r137, r139, r167, r173, r197, r229, r241, r251, r277, r349, r401, r487, r953] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_254 : Excludes 16275419 16340955 :=
  W49.LinearWheelTile.excludes_block 16275419 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r109, r113, r131, r137, r139, r167, r173, r181, r199, r227, r277, r443, r739, r1301] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_255 : Excludes 16340955 16406491 :=
  W49.LinearWheelTile.excludes_block 16340955 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r113, r131, r137, r139, r151, r191, r199, r223, r251, r257, r353, r683] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_256 : Excludes 16406491 16472027 :=
  W49.LinearWheelTile.excludes_block 16406491 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r137, r139, r163, r173, r197, r199, r227, r229, r239, r277, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_257 : Excludes 16472027 16537563 :=
  W49.LinearWheelTile.excludes_block 16472027 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r131, r137, r139, r149, r151, r157, r167, r181, r193, r251, r269, r373] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_258 : Excludes 16537563 16603099 :=
  W49.LinearWheelTile.excludes_block 16537563 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r131, r137, r151, r167, r173, r179, r193, r199, r263, r281, r1181] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_259 : Excludes 16603099 16668635 :=
  W49.LinearWheelTile.excludes_block 16603099 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r89, r97, r101, r103, r107, r113, r131, r139, r157, r181, r191, r211, r223, r227, r241, r337, r347, r433, r503, r911] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_260 : Excludes 16668635 16734171 :=
  W49.LinearWheelTile.excludes_block 16668635 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r107, r109, r113, r127, r131, r137, r139, r157, r179, r251, r283, r337, r389, r397, r727] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_261 : Excludes 16734171 16799707 :=
  W49.LinearWheelTile.excludes_block 16734171 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r131, r139, r151, r157, r163, r167, r173, r193, r233, r239, r281, r353, r383, r631, r1249] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_262 : Excludes 16799707 16865243 :=
  W49.LinearWheelTile.excludes_block 16799707 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r107, r127, r131, r137, r139, r149, r151, r179, r191, r199, r211, r227, r257, r293, r547, r607] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_263 : Excludes 16865243 16930779 :=
  W49.LinearWheelTile.excludes_block 16865243 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r139, r167, r181, r199, r227, r229, r281, r379, r421] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_264 : Excludes 16930779 16996315 :=
  W49.LinearWheelTile.excludes_block 16930779 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r139, r149, r157, r163, r193, r223, r227, r229, r281, r347, r617] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_265 : Excludes 16996315 17061851 :=
  W49.LinearWheelTile.excludes_block 16996315 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r173, r193, r197, r239, r271, r283, r499, r691] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_266 : Excludes 17061851 17127387 :=
  W49.LinearWheelTile.excludes_block 17061851 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r127, r131, r137, r139, r149, r151, r157, r167, r173, r193, r199, r229, r271, r349, r4337] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_267 : Excludes 17127387 17192923 :=
  W49.LinearWheelTile.excludes_block 17127387 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r139, r149, r157, r167, r193, r227, r257, r277] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_268 : Excludes 17192923 17258459 :=
  W49.LinearWheelTile.excludes_block 17192923 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r107, r109, r127, r139, r149, r157, r163, r179, r181, r191, r193, r241, r263, r277, r283, r293, r313, r397, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_269 : Excludes 17258459 17323995 :=
  W49.LinearWheelTile.excludes_block 17258459 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r113, r127, r139, r149, r163, r167, r179, r181, r307, r311, r331, r439, r569, r1559] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_270 : Excludes 17323995 17389531 :=
  W49.LinearWheelTile.excludes_block 17323995 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r139, r149, r163, r173, r181, r193, r257, r271, r307, r347, r523, r641, r2011] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_271 : Excludes 17389531 17455067 :=
  W49.LinearWheelTile.excludes_block 17389531 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r109, r127, r131, r149, r157, r173, r197, r227, r233, r263, r293, r331, r367, r593] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_272 : Excludes 17455067 17520603 :=
  W49.LinearWheelTile.excludes_block 17455067 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r139, r149, r151, r173, r223, r239, r271, r281, r401, r617] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_273 : Excludes 17520603 17586139 :=
  W49.LinearWheelTile.excludes_block 17520603 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r83, r89, r97, r101, r107, r109, r113, r131, r137, r139, r149, r151, r163, r167, r191, r199, r263, r269, r277, r281, r367, r449, r547] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_274 : Excludes 17586139 17651675 :=
  W49.LinearWheelTile.excludes_block 17586139 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r103, r107, r109, r113, r131, r137, r149, r151, r163, r179, r181, r193, r199, r227, r2437] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_275 : Excludes 17651675 17717211 :=
  W49.LinearWheelTile.excludes_block 17651675 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r151, r199, r211, r223, r227, r251, r257, r271, r277, r2237] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_276 : Excludes 17717211 17782747 :=
  W49.LinearWheelTile.excludes_block 17717211 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r97, r101, r103, r107, r109, r113, r131, r137, r139, r151, r157, r173, r191, r193, r197, r367, r379, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_277 : Excludes 17782747 17848283 :=
  W49.LinearWheelTile.excludes_block 17782747 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r113, r131, r137, r139, r149, r151, r181, r229, r359, r383, r1039, r1399] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_278 : Excludes 17848283 17913819 :=
  W49.LinearWheelTile.excludes_block 17848283 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r137, r139, r149, r151, r157, r179, r199, r239, r271, r281, r283, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_279 : Excludes 17913819 17979355 :=
  W49.LinearWheelTile.excludes_block 17913819 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r101, r107, r109, r113, r127, r139, r167, r179, r181, r191, r193, r211, r223, r239, r241, r251, r257, r947] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_280 : Excludes 17979355 18044891 :=
  W49.LinearWheelTile.excludes_block 17979355 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r157, r181, r199, r233, r251, r3539] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_281 : Excludes 18044891 18110427 :=
  W49.LinearWheelTile.excludes_block 18044891 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r71, r73, r79, r83, r89, r101, r107, r109, r113, r127, r131, r139, r163, r173, r197, r199, r227, r229, r251, r281, r283, r293, r443, r541, r1163] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_282 : Excludes 18110427 18175963 :=
  W49.LinearWheelTile.excludes_block 18110427 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r97, r101, r103, r107, r109, r127, r131, r137, r139, r151, r163, r173, r179, r181, r199, r227, r281, r379, r607, r1093] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_283 : Excludes 18175963 18241499 :=
  W49.LinearWheelTile.excludes_block 18175963 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r107, r109, r127, r131, r137, r139, r157, r163, r173, r191, r193, r337, r701] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_284 : Excludes 18241499 18307035 :=
  W49.LinearWheelTile.excludes_block 18241499 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r163, r167, r179, r181, r193, r211, r241, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_285 : Excludes 18307035 18372571 :=
  W49.LinearWheelTile.excludes_block 18307035 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r113, r127, r131, r137, r139, r149, r157, r163, r167, r197, r229, r241, r281, r311, r523] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_286 : Excludes 18372571 18438107 :=
  W49.LinearWheelTile.excludes_block 18372571 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r139, r167, r179, r181, r197, r277, r607, r3527] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_287 : Excludes 18438107 18503643 :=
  W49.LinearWheelTile.excludes_block 18438107 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r157, r163, r167, r199, r269, r281, r479, r491, r941] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_288 : Excludes 18503643 18569179 :=
  W49.LinearWheelTile.excludes_block 18503643 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r101, r107, r109, r113, r127, r131, r137, r191, r193, r199, r233, r283, r311, r349, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_289 : Excludes 18569179 18634715 :=
  W49.LinearWheelTile.excludes_block 18569179 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r109, r113, r127, r131, r137, r139, r149, r167, r173, r199, r307, r643] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_290 : Excludes 18634715 18700251 :=
  W49.LinearWheelTile.excludes_block 18634715 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r127, r139, r149, r157, r167, r181, r191, r197, r223, r431] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_291 : Excludes 18700251 18765787 :=
  W49.LinearWheelTile.excludes_block 18700251 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r107, r109, r113, r127, r131, r137, r149, r157, r167, r191, r197, r211, r229, r293, r727] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_292 : Excludes 18765787 18831323 :=
  W49.LinearWheelTile.excludes_block 18765787 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r139, r149, r157, r167, r181, r197, r199, r239, r449, r11087] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_293 : Excludes 18831323 18896859 :=
  W49.LinearWheelTile.excludes_block 18831323 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r109, r113, r127, r139, r151, r157, r163, r173, r241, r269, r397, r1801] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_294 : Excludes 18896859 18962395 :=
  W49.LinearWheelTile.excludes_block 18896859 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r167, r179, r193, r197, r241, r263] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_295 : Excludes 18962395 19027931 :=
  W49.LinearWheelTile.excludes_block 18962395 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r131, r157, r167, r179, r197, r227, r229, r251, r349, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_296 : Excludes 19027931 19093467 :=
  W49.LinearWheelTile.excludes_block 19027931 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r149, r157, r181, r193, r223, r317, r379] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_297 : Excludes 19093467 19159003 :=
  W49.LinearWheelTile.excludes_block 19093467 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r131, r137, r139, r149, r157, r181, r191, r193, r233, r239, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_298 : Excludes 19159003 19224539 :=
  W49.LinearWheelTile.excludes_block 19159003 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r131, r137, r139, r151, r157, r173, r181, r211, r269, r389] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_299 : Excludes 19224539 19290075 :=
  W49.LinearWheelTile.excludes_block 19224539 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r139, r149, r163, r167, r179, r181, r191, r197, r211, r317, r331, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_300 : Excludes 19290075 19355611 :=
  W49.LinearWheelTile.excludes_block 19290075 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r103, r107, r109, r127, r131, r139, r149, r151, r157, r173, r283, r349, r641, r733] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_301 : Excludes 19355611 19421147 :=
  W49.LinearWheelTile.excludes_block 19355611 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r137, r149, r151, r167, r173, r179, r211, r349, r487] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_302 : Excludes 19421147 19486683 :=
  W49.LinearWheelTile.excludes_block 19421147 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r113, r127, r131, r139, r149, r151, r173, r181, r191, r197, r283, r397, r659] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_303 : Excludes 19486683 19552219 :=
  W49.LinearWheelTile.excludes_block 19486683 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r137, r139, r151, r157, r163, r173, r181, r197, r199, r223, r263, r281, r313, r349, r367, r709, r727, r929, r1013] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_304 : Excludes 19552219 19617755 :=
  W49.LinearWheelTile.excludes_block 19552219 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r139, r149, r157, r191, r197, r199, r211, r349, r367, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_305 : Excludes 19617755 19683291 :=
  W49.LinearWheelTile.excludes_block 19617755 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r101, r103, r109, r127, r131, r139, r149, r151, r157, r163, r173, r179, r181, r191, r211, r227, r281, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_306 : Excludes 19683291 19748827 :=
  W49.LinearWheelTile.excludes_block 19683291 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r131, r139, r151, r163, r167, r173, r191, r193, r211, r233, r251, r277, r293, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_307 : Excludes 19748827 19814363 :=
  W49.LinearWheelTile.excludes_block 19748827 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r137, r139, r149, r151, r191, r227, r251, r313, r367, r379, r853] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_308 : Excludes 19814363 19879899 :=
  W49.LinearWheelTile.excludes_block 19814363 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r127, r139, r163, r179, r191, r197, r223, r233, r311, r347, r367, r379, r2011] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_309 : Excludes 19879899 19945435 :=
  W49.LinearWheelTile.excludes_block 19879899 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r107, r109, r113, r127, r131, r139, r149, r151, r167, r199, r223, r257, r271, r433, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_310 : Excludes 19945435 20010971 :=
  W49.LinearWheelTile.excludes_block 19945435 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r107, r109, r113, r127, r131, r137, r139, r149, r151, r163, r167, r191, r193, r211, r251, r263, r283, r311, r433, r2063] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_311 : Excludes 20010971 20076507 :=
  W49.LinearWheelTile.excludes_block 20010971 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r137, r151, r167, r193, r227, r239, r241, r263, r281, r367, r757] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_312 : Excludes 20076507 20142043 :=
  W49.LinearWheelTile.excludes_block 20076507 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r137, r149, r151, r157, r179, r223, r251, r269, r281, r293] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_313 : Excludes 20142043 20207579 :=
  W49.LinearWheelTile.excludes_block 20142043 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r127, r131, r137, r139, r157, r163, r173, r193, r197, r227, r263, r359, r599, r1231] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_314 : Excludes 20207579 20273115 :=
  W49.LinearWheelTile.excludes_block 20207579 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r107, r109, r113, r131, r137, r149, r157, r163, r191, r211, r227, r293, r389, r773] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_315 : Excludes 20273115 20338651 :=
  W49.LinearWheelTile.excludes_block 20273115 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r127, r149, r163, r167, r173, r181, r191, r193, r199, r223, r263, r419, r571, r787] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_316 : Excludes 20338651 20404187 :=
  W49.LinearWheelTile.excludes_block 20338651 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r149, r151, r157, r163, r173, r193, r199, r359, r521] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_317 : Excludes 20404187 20469723 :=
  W49.LinearWheelTile.excludes_block 20404187 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r113, r127, r131, r137, r139, r151, r163, r167, r179, r181, r191, r193, r197, r229, r829] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_318 : Excludes 20469723 20535259 :=
  W49.LinearWheelTile.excludes_block 20469723 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r137, r173, r181, r191, r227, r311, r421, r563, r683] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_319 : Excludes 20535259 20600795 :=
  W49.LinearWheelTile.excludes_block 20535259 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r139, r151, r223, r257, r421, r619, r1223] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_320 : Excludes 20600795 20666331 :=
  W49.LinearWheelTile.excludes_block 20600795 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r127, r131, r137, r149, r151, r157, r181, r197, r239, r241, r331, r349, r409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_321 : Excludes 20666331 20731867 :=
  W49.LinearWheelTile.excludes_block 20666331 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r157, r173, r191, r197, r199, r229, r311, r313] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_322 : Excludes 20731867 20797403 :=
  W49.LinearWheelTile.excludes_block 20731867 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r97, r101, r103, r107, r109, r127, r131, r137, r151, r167, r173, r193, r229, r277, r397, r977] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_323 : Excludes 20797403 20862939 :=
  W49.LinearWheelTile.excludes_block 20797403 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r107, r109, r113, r137, r151, r157, r179, r223, r227, r229, r251, r349, r487, r641, r787] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_324 : Excludes 20862939 20928475 :=
  W49.LinearWheelTile.excludes_block 20862939 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r67, r71, r73, r79, r83, r89, r101, r103, r109, r127, r131, r137, r139, r157, r173, r181, r197, r223, r227, r239, r241, r271, r293, r331, r353, r433, r457, r1279] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_325 : Excludes 20928475 20994011 :=
  W49.LinearWheelTile.excludes_block 20928475 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r113, r127, r151, r157, r163, r173, r179, r193, r271, r331, r353, r359, r769] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_326 : Excludes 20994011 21059547 :=
  W49.LinearWheelTile.excludes_block 20994011 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r131, r139, r163, r179, r191, r223, r233, r379, r431] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_327 : Excludes 21059547 21125083 :=
  W49.LinearWheelTile.excludes_block 21059547 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r101, r103, r109, r113, r127, r139, r149, r167, r181, r211, r307, r317, r521, r811, r883, r54829] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_328 : Excludes 21125083 21190619 :=
  W49.LinearWheelTile.excludes_block 21125083 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r139, r149, r167, r179, r191, r193, r197, r199, r283, r557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_329 : Excludes 21190619 21256155 :=
  W49.LinearWheelTile.excludes_block 21190619 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r113, r131, r137, r151, r163, r167, r173, r191, r229, r239, r313, r331, r1201] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_330 : Excludes 21256155 21321691 :=
  W49.LinearWheelTile.excludes_block 21256155 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r163, r173, r181, r191, r193, r197, r199, r223, r251, r283] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_331 : Excludes 21321691 21387227 :=
  W49.LinearWheelTile.excludes_block 21321691 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r139, r149, r157, r193, r211, r227, r229, r233, r251, r271, r281, r317, r347, r379, r691] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_332 : Excludes 21387227 21452763 :=
  W49.LinearWheelTile.excludes_block 21387227 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r139, r157, r163, r179, r181, r191, r197, r233, r431, r461, r977] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_333 : Excludes 21452763 21518299 :=
  W49.LinearWheelTile.excludes_block 21452763 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r89, r97, r103, r109, r113, r127, r131, r137, r139, r151, r157, r163, r167, r181, r193, r199, r239, r1187, r1409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_334 : Excludes 21518299 21583835 :=
  W49.LinearWheelTile.excludes_block 21518299 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r97, r103, r107, r109, r113, r127, r131, r137, r139, r149, r157, r163, r167, r173, r179, r197, r211, r233, r251, r461, r2273] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_335 : Excludes 21583835 21649371 :=
  W49.LinearWheelTile.excludes_block 21583835 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r149, r163, r191, r197, r251, r263, r277, r379, r383, r397, r541, r997] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_336 : Excludes 21649371 21714907 :=
  W49.LinearWheelTile.excludes_block 21649371 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r139, r149, r151, r197, r199, r211, r239, r401, r419, r1693] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_337 : Excludes 21714907 21780443 :=
  W49.LinearWheelTile.excludes_block 21714907 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r127, r131, r149, r173, r193, r197, r241, r257, r277, r509, r941, r1553] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_338 : Excludes 21780443 21845979 :=
  W49.LinearWheelTile.excludes_block 21780443 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r109, r113, r127, r149, r151, r157, r163, r173, r181, r197, r241, r257] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_339 : Excludes 21845979 21911515 :=
  W49.LinearWheelTile.excludes_block 21845979 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r163, r173, r223, r251, r313, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_340 : Excludes 21911515 21977051 :=
  W49.LinearWheelTile.excludes_block 21911515 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r137, r139, r149, r151, r163, r179, r191, r199, r211, r251, r277, r353, r409, r463, r607] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_341 : Excludes 21977051 22042587 :=
  W49.LinearWheelTile.excludes_block 21977051 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r149, r151, r157, r163, r173, r241, r263, r599] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_342 : Excludes 22042587 22108123 :=
  W49.LinearWheelTile.excludes_block 22042587 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r113, r127, r131, r139, r151, r197, r233, r251, r257, r307, r367, r421, r439] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_343 : Excludes 22108123 22173659 :=
  W49.LinearWheelTile.excludes_block 22108123 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r101, r103, r109, r113, r127, r131, r151, r163, r167, r179, r197, r233, r241, r251, r307, r331, r709] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_344 : Excludes 22173659 22239195 :=
  W49.LinearWheelTile.excludes_block 22173659 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r137, r139, r149, r179, r181, r197, r223, r233, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_345 : Excludes 22239195 22304731 :=
  W49.LinearWheelTile.excludes_block 22239195 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r149, r167, r173, r179, r191, r193, r199, r223, r229, r353, r367, r373, r443, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_346 : Excludes 22304731 22370267 :=
  W49.LinearWheelTile.excludes_block 22304731 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r137, r139, r149, r151, r191, r197, r233, r269, r877] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_347 : Excludes 22370267 22435803 :=
  W49.LinearWheelTile.excludes_block 22370267 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r151, r197, r251, r257, r271, r317, r563] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_348 : Excludes 22435803 22501339 :=
  W49.LinearWheelTile.excludes_block 22435803 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r179, r191, r199, r229, r313, r541] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_349 : Excludes 22501339 22566875 :=
  W49.LinearWheelTile.excludes_block 22501339 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r149, r157, r167, r173, r191, r211, r281, r307, r337, r359, r431, r439, r761, r797, r1301] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_350 : Excludes 22566875 22632411 :=
  W49.LinearWheelTile.excludes_block 22566875 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r149, r157, r163, r173, r191, r193, r223, r269, r293, r337, r347, r409] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_351 : Excludes 22632411 22697947 :=
  W49.LinearWheelTile.excludes_block 22632411 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r131, r139, r149, r151, r157, r167, r179, r181, r223, r239, r241, r521] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_352 : Excludes 22697947 22763483 :=
  W49.LinearWheelTile.excludes_block 22697947 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r151, r157, r179, r193, r199, r283, r313, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_353 : Excludes 22763483 22829019 :=
  W49.LinearWheelTile.excludes_block 22763483 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r113, r127, r137, r149, r157, r163, r167, r197, r223, r229, r281, r293, r317, r331, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_354 : Excludes 22829019 22894555 :=
  W49.LinearWheelTile.excludes_block 22829019 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r167, r173, r193, r257, r353, r397, r457, r577, r2141] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_355 : Excludes 22894555 22960091 :=
  W49.LinearWheelTile.excludes_block 22894555 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r107, r109, r127, r131, r137, r149, r163, r199, r281, r283, r349, r457, r769] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_356 : Excludes 22960091 23025627 :=
  W49.LinearWheelTile.excludes_block 22960091 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r107, r109, r113, r127, r131, r137, r167, r191, r197, r199, r223, r277, r293, r307, r373, r557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_357 : Excludes 23025627 23091163 :=
  W49.LinearWheelTile.excludes_block 23025627 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r151, r173, r181, r191, r197, r227, r307, r383] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_358 : Excludes 23091163 23156699 :=
  W49.LinearWheelTile.excludes_block 23091163 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r107, r113, r127, r131, r137, r139, r151, r173, r191, r197, r227, r229, r251, r263] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_359 : Excludes 23156699 23222235 :=
  W49.LinearWheelTile.excludes_block 23156699 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r137, r139, r151, r167, r179, r191, r193, r229, r239, r241, r331, r397, r503] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_360 : Excludes 23222235 23287771 :=
  W49.LinearWheelTile.excludes_block 23222235 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r137, r149, r163, r173, r211, r227, r239, r313, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_361 : Excludes 23287771 23353307 :=
  W49.LinearWheelTile.excludes_block 23287771 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r137, r139, r149, r167, r173, r197, r227, r421, r479, r677, r727] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_362 : Excludes 23353307 23418843 :=
  W49.LinearWheelTile.excludes_block 23353307 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r139, r149, r163, r191, r193, r199, r211, r233, r239, r269, r419, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_363 : Excludes 23418843 23484379 :=
  W49.LinearWheelTile.excludes_block 23418843 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r131, r139, r149, r157, r179, r181, r211, r223, r233, r269, r307, r401, r421, r439, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_364 : Excludes 23484379 23549915 :=
  W49.LinearWheelTile.excludes_block 23484379 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r113, r127, r137, r149, r157, r163, r167, r181, r191, r193, r211, r223, r271, r337, r353, r613, r641] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_365 : Excludes 23549915 23615451 :=
  W49.LinearWheelTile.excludes_block 23549915 65536 [r17, r19, r23, r29, r31, r37, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r139, r163, r167, r197, r199, r211, r239, r269, r307, r337, r397, r653] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_366 : Excludes 23615451 23680987 :=
  W49.LinearWheelTile.excludes_block 23615451 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r107, r113, r127, r137, r139, r149, r167, r181, r197, r199, r241, r269, r271, r283, r373, r379] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_367 : Excludes 23680987 23746523 :=
  W49.LinearWheelTile.excludes_block 23680987 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r101, r103, r109, r127, r131, r137, r139, r149, r157, r167, r191, r223, r257, r271, r281, r359, r643] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_368 : Excludes 23746523 23812059 :=
  W49.LinearWheelTile.excludes_block 23746523 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r127, r131, r137, r149, r163, r167, r199, r229, r233, r263, r431, r1091] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_369 : Excludes 23812059 23877595 :=
  W49.LinearWheelTile.excludes_block 23812059 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r139, r149, r157, r163, r167, r173, r179, r191, r197, r227, r239, r257, r313, r347, r757] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_370 : Excludes 23877595 23943131 :=
  W49.LinearWheelTile.excludes_block 23877595 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r163, r191, r199, r233, r251, r307, r313, r401, r419, r827] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_371 : Excludes 23943131 24008667 :=
  W49.LinearWheelTile.excludes_block 23943131 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r101, r109, r113, r127, r131, r139, r149, r151, r163, r167, r197, r227, r229, r401, r409, r619] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_372 : Excludes 24008667 24074203 :=
  W49.LinearWheelTile.excludes_block 24008667 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r137, r157, r179, r191, r197, r211, r233, r257, r281, r317] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_373 : Excludes 24074203 24139739 :=
  W49.LinearWheelTile.excludes_block 24074203 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r113, r131, r137, r139, r149, r163, r173, r181, r197, r199, r227, r229, r269, r499, r643] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_374 : Excludes 24139739 24205275 :=
  W49.LinearWheelTile.excludes_block 24139739 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r131, r139, r149, r157, r163, r173, r181, r191, r199, r211, r353, r463, r881, r919, r1481] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_375 : Excludes 24205275 24270811 :=
  W49.LinearWheelTile.excludes_block 24205275 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r107, r109, r127, r131, r137, r149, r151, r157, r263, r401, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_376 : Excludes 24270811 24336347 :=
  W49.LinearWheelTile.excludes_block 24270811 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r139, r151, r157, r179, r223, r239, r257, r313, r317, r757, r3469] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_377 : Excludes 24336347 24401883 :=
  W49.LinearWheelTile.excludes_block 24336347 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r139, r163, r173, r193, r199, r211, r251, r307, r337, r347, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_378 : Excludes 24401883 24467419 :=
  W49.LinearWheelTile.excludes_block 24401883 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r83, r89, r101, r103, r107, r113, r131, r137, r139, r149, r151, r157, r163, r173, r181, r191, r211, r251, r349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_379 : Excludes 24467419 24532955 :=
  W49.LinearWheelTile.excludes_block 24467419 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r137, r149, r163, r173, r179, r181, r199, r223, r229, r251, r257, r373, r1193, r1399] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_380 : Excludes 24532955 24598491 :=
  W49.LinearWheelTile.excludes_block 24532955 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r149, r157, r163, r167, r173, r181, r241, r281, r313, r337, r367, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_381 : Excludes 24598491 24664027 :=
  W49.LinearWheelTile.excludes_block 24598491 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r137, r163, r167, r173, r179, r193, r199, r229, r257, r373, r541, r569] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_382 : Excludes 24664027 24729563 :=
  W49.LinearWheelTile.excludes_block 24664027 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r107, r113, r131, r137, r149, r151, r157, r163, r173, r257, r263, r269, r463] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_383 : Excludes 24729563 24795099 :=
  W49.LinearWheelTile.excludes_block 24729563 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r127, r137, r139, r149, r157, r167, r199, r211, r317, r647] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_384 : Excludes 24795099 24860635 :=
  W49.LinearWheelTile.excludes_block 24795099 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r101, r103, r107, r109, r113, r137, r139, r149, r151, r163, r173, r191, r223, r229, r263, r269, r317, r719, r1031] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_385 : Excludes 24860635 24926171 :=
  W49.LinearWheelTile.excludes_block 24860635 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r107, r113, r127, r131, r137, r139, r151, r167, r173, r181, r211, r233, r263, r269, r281, r4049] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_386 : Excludes 24926171 24991707 :=
  W49.LinearWheelTile.excludes_block 24926171 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r109, r127, r131, r137, r139, r151, r157, r163, r191, r211, r241, r503] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_387 : Excludes 24991707 25057243 :=
  W49.LinearWheelTile.excludes_block 24991707 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r79, r83, r97, r101, r103, r107, r109, r127, r137, r151, r163, r173, r179, r191, r193, r211, r223, r263, r271, r547] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_388 : Excludes 25057243 25122779 :=
  W49.LinearWheelTile.excludes_block 25057243 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r101, r103, r109, r113, r127, r131, r137, r167, r173, r197, r199, r211, r239, r251] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_389 : Excludes 25122779 25188315 :=
  W49.LinearWheelTile.excludes_block 25122779 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r113, r127, r137, r139, r149, r179, r181, r191, r251, r263, r269, r307, r349, r397] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_390 : Excludes 25188315 25253851 :=
  W49.LinearWheelTile.excludes_block 25188315 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r103, r109, r113, r127, r137, r151, r157, r163, r173, r179, r181, r227, r233, r271, r373, r479] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_391 : Excludes 25253851 25319387 :=
  W49.LinearWheelTile.excludes_block 25253851 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r127, r131, r137, r157, r163, r197, r227, r233, r239, r241, r251, r269, r293, r389] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_392 : Excludes 25319387 25384923 :=
  W49.LinearWheelTile.excludes_block 25319387 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r107, r113, r127, r131, r137, r151, r163, r197, r241, r331] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_393 : Excludes 25384923 25450459 :=
  W49.LinearWheelTile.excludes_block 25384923 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r131, r151, r167, r179, r191, r193, r233, r239, r293, r331, r359, r881, r1759] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_394 : Excludes 25450459 25515995 :=
  W49.LinearWheelTile.excludes_block 25450459 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r101, r103, r109, r113, r137, r139, r163, r167, r193, r211, r229, r433, r601] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_395 : Excludes 25515995 25581531 :=
  W49.LinearWheelTile.excludes_block 25515995 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r107, r109, r113, r137, r139, r149, r163, r167, r173, r179, r191, r199, r211, r269] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_396 : Excludes 25581531 25647067 :=
  W49.LinearWheelTile.excludes_block 25581531 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r131, r139, r157, r163, r173, r179, r181, r227, r283, r353, r449, r757, r863] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_397 : Excludes 25647067 25712603 :=
  W49.LinearWheelTile.excludes_block 25647067 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r97, r107, r109, r113, r127, r137, r139, r149, r151, r157, r163, r179, r191, r197, r199, r233, r239, r241] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_398 : Excludes 25712603 25778139 :=
  W49.LinearWheelTile.excludes_block 25712603 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r151, r157, r167, r197, r199, r211, r227, r239, r269, r331, r557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_399 : Excludes 25778139 25843675 :=
  W49.LinearWheelTile.excludes_block 25778139 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r101, r103, r109, r113, r127, r131, r137, r139, r151, r157, r167, r173, r223, r257, r269, r281, r347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_400 : Excludes 25843675 25909211 :=
  W49.LinearWheelTile.excludes_block 25843675 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r163, r167, r173, r181, r199, r251, r277] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_401 : Excludes 25909211 25974747 :=
  W49.LinearWheelTile.excludes_block 25909211 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r103, r107, r109, r113, r137, r149, r157, r173, r197, r223, r251, r313, r331, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_402 : Excludes 25974747 26040283 :=
  W49.LinearWheelTile.excludes_block 25974747 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r139, r151, r157, r179, r191, r227, r281, r311, r383, r397, r859] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_403 : Excludes 26040283 26105819 :=
  W49.LinearWheelTile.excludes_block 26040283 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r53, r59, r61, r67, r71, r73, r83, r89, r97, r103, r107, r109, r113, r127, r131, r137, r139, r157, r163, r173, r197, r223, r269, r271, r359, r769] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_404 : Excludes 26105819 26171355 :=
  W49.LinearWheelTile.excludes_block 26105819 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r127, r137, r139, r149, r157, r163, r173, r179, r181, r193, r199, r239, r1297] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_405 : Excludes 26171355 26236891 :=
  W49.LinearWheelTile.excludes_block 26171355 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r101, r103, r113, r127, r149, r151, r157, r179, r197, r229, r251, r271, r311, r359, r379, r397, r499, r619] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_406 : Excludes 26236891 26302427 :=
  W49.LinearWheelTile.excludes_block 26236891 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r163, r179, r197, r277, r353, r359] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_407 : Excludes 26302427 26367963 :=
  W49.LinearWheelTile.excludes_block 26302427 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r127, r131, r167, r173, r191, r199, r239, r263, r397, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_408 : Excludes 26367963 26433499 :=
  W49.LinearWheelTile.excludes_block 26367963 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r73, r79, r83, r89, r97, r101, r107, r113, r127, r137, r139, r149, r157, r163, r173, r251, r277, r283, r311, r317, r401, r3967] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_409 : Excludes 26433499 26499035 :=
  W49.LinearWheelTile.excludes_block 26433499 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r137, r149, r151, r173, r193, r277, r353, r499] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_410 : Excludes 26499035 26564571 :=
  W49.LinearWheelTile.excludes_block 26499035 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r139, r149, r151, r179, r191, r199, r211, r223, r239, r277, r307] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_411 : Excludes 26564571 26630107 :=
  W49.LinearWheelTile.excludes_block 26564571 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r131, r139, r149, r179, r191, r211, r241, r271, r293, r2393] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_412 : Excludes 26630107 26695643 :=
  W49.LinearWheelTile.excludes_block 26630107 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r127, r131, r139, r149, r151, r191, r197, r211, r227, r277, r347, r353, r409, r577] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_413 : Excludes 26695643 26761179 :=
  W49.LinearWheelTile.excludes_block 26695643 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r151, r173, r179, r193, r311, r647] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_414 : Excludes 26761179 26826715 :=
  W49.LinearWheelTile.excludes_block 26761179 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r113, r127, r131, r137, r139, r149, r151, r173, r181] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_415 : Excludes 26826715 26892251 :=
  W49.LinearWheelTile.excludes_block 26826715 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r89, r101, r109, r113, r137, r139, r149, r151, r157, r167, r173, r191, r193, r199, r227, r283, r347, r487, r617] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_416 : Excludes 26892251 26957787 :=
  W49.LinearWheelTile.excludes_block 26892251 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r83, r89, r97, r101, r103, r107, r109, r127, r131, r137, r139, r151, r157, r163, r173, r181, r197, r199, r257, r307, r389, r467, r571, r613, r827] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_417 : Excludes 26957787 27023323 :=
  W49.LinearWheelTile.excludes_block 26957787 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r127, r137, r139, r151, r157, r191, r193, r223, r277, r313, r353] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_418 : Excludes 27023323 27088859 :=
  W49.LinearWheelTile.excludes_block 27023323 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r67, r71, r73, r79, r83, r89, r97, r103, r107, r109, r113, r127, r131, r151, r163, r167, r173, r179, r199, r223, r293, r313, r347, r541, r571] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_419 : Excludes 27088859 27154395 :=
  W49.LinearWheelTile.excludes_block 27088859 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r103, r127, r131, r137, r139, r149, r179, r181, r191, r223, r227, r233, r263, r439, r457, r463, r941] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_420 : Excludes 27154395 27219931 :=
  W49.LinearWheelTile.excludes_block 27154395 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r101, r103, r107, r109, r127, r131, r137, r149, r151, r163, r191, r199, r241, r251, r263, r1103, r1753] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_421 : Excludes 27219931 27285467 :=
  W49.LinearWheelTile.excludes_block 27219931 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r109, r131, r137, r139, r179, r181, r193, r223, r227, r239, r271, r307, r311, r367, r401] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_422 : Excludes 27285467 27351003 :=
  W49.LinearWheelTile.excludes_block 27285467 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r137, r167, r181, r191, r193, r197, r199, r223, r257, r269, r373, r389] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_423 : Excludes 27351003 27416539 :=
  W49.LinearWheelTile.excludes_block 27351003 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r71, r73, r79, r83, r89, r97, r101, r103, r107, r127, r131, r137, r139, r157, r167, r179, r181, r193, r197, r211, r223, r269, r337, r379] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_424 : Excludes 27416539 27482075 :=
  W49.LinearWheelTile.excludes_block 27416539 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r109, r113, r127, r131, r137, r139, r149, r151, r157, r191, r193, r317, r349, r379] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_425 : Excludes 27482075 27547611 :=
  W49.LinearWheelTile.excludes_block 27482075 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r101, r103, r107, r109, r113, r127, r131, r139, r149, r151, r167, r181, r199, r223, r331, r857] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_426 : Excludes 27547611 27613147 :=
  W49.LinearWheelTile.excludes_block 27547611 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r89, r97, r101, r103, r109, r113, r127, r139, r149, r151, r157, r167, r173, r181, r233, r251, r281, r307, r467] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_427 : Excludes 27613147 27678683 :=
  W49.LinearWheelTile.excludes_block 27613147 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r89, r101, r103, r107, r109, r113, r127, r131, r137, r139, r151, r157, r179, r193, r199, r223, r233, r257, r367, r419, r457, r523] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_428 : Excludes 27678683 27744219 :=
  W49.LinearWheelTile.excludes_block 27678683 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r103, r109, r127, r131, r137, r149, r157, r167, r173, r181, r311, r353, r433] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_429 : Excludes 27744219 27750028 :=
  W49.LinearWheelTile.excludes_block 27744219 5809 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r79, r127, r139, r409] (by decide +kernel)

private theorem joined_0 : Excludes 1 1784829 :=
  (join (join (join (join (join block_0 block_1) (join block_2 block_3)) (join (join block_4 block_5) (join block_6 block_7))) (join (join (join block_8 block_9) (join block_10 block_11)) (join (join block_12 block_13) (join block_14 block_15)))) (join (join (join (join block_16 block_17) (join block_18 block_19)) (join (join block_20 block_21) (join block_22 block_23))) (join (join (join block_24 block_25) (join block_26 block_27)) (join (join block_28 block_29) (join block_30 block_31)))))

private theorem joined_1 : Excludes 1784829 3823579 :=
  (join (join (join (join (join block_32 block_33) (join block_34 block_35)) (join (join block_36 block_37) (join block_38 block_39))) (join (join (join block_40 block_41) (join block_42 block_43)) (join (join block_44 block_45) (join block_46 block_47)))) (join (join (join (join block_48 block_49) (join block_50 block_51)) (join (join block_52 block_53) (join block_54 block_55))) (join (join (join block_56 block_57) (join block_58 block_59)) (join (join block_60 block_61) (join block_62 block_63)))))

private theorem joined_2 : Excludes 3823579 5920731 :=
  (join (join (join (join (join block_64 block_65) (join block_66 block_67)) (join (join block_68 block_69) (join block_70 block_71))) (join (join (join block_72 block_73) (join block_74 block_75)) (join (join block_76 block_77) (join block_78 block_79)))) (join (join (join (join block_80 block_81) (join block_82 block_83)) (join (join block_84 block_85) (join block_86 block_87))) (join (join (join block_88 block_89) (join block_90 block_91)) (join (join block_92 block_93) (join block_94 block_95)))))

private theorem joined_3 : Excludes 5920731 8017883 :=
  (join (join (join (join (join block_96 block_97) (join block_98 block_99)) (join (join block_100 block_101) (join block_102 block_103))) (join (join (join block_104 block_105) (join block_106 block_107)) (join (join block_108 block_109) (join block_110 block_111)))) (join (join (join (join block_112 block_113) (join block_114 block_115)) (join (join block_116 block_117) (join block_118 block_119))) (join (join (join block_120 block_121) (join block_122 block_123)) (join (join block_124 block_125) (join block_126 block_127)))))

private theorem joined_4 : Excludes 8017883 10115035 :=
  (join (join (join (join (join block_128 block_129) (join block_130 block_131)) (join (join block_132 block_133) (join block_134 block_135))) (join (join (join block_136 block_137) (join block_138 block_139)) (join (join block_140 block_141) (join block_142 block_143)))) (join (join (join (join block_144 block_145) (join block_146 block_147)) (join (join block_148 block_149) (join block_150 block_151))) (join (join (join block_152 block_153) (join block_154 block_155)) (join (join block_156 block_157) (join block_158 block_159)))))

private theorem joined_5 : Excludes 10115035 12212187 :=
  (join (join (join (join (join block_160 block_161) (join block_162 block_163)) (join (join block_164 block_165) (join block_166 block_167))) (join (join (join block_168 block_169) (join block_170 block_171)) (join (join block_172 block_173) (join block_174 block_175)))) (join (join (join (join block_176 block_177) (join block_178 block_179)) (join (join block_180 block_181) (join block_182 block_183))) (join (join (join block_184 block_185) (join block_186 block_187)) (join (join block_188 block_189) (join block_190 block_191)))))

private theorem joined_6 : Excludes 12212187 14309339 :=
  (join (join (join (join (join block_192 block_193) (join block_194 block_195)) (join (join block_196 block_197) (join block_198 block_199))) (join (join (join block_200 block_201) (join block_202 block_203)) (join (join block_204 block_205) (join block_206 block_207)))) (join (join (join (join block_208 block_209) (join block_210 block_211)) (join (join block_212 block_213) (join block_214 block_215))) (join (join (join block_216 block_217) (join block_218 block_219)) (join (join block_220 block_221) (join block_222 block_223)))))

private theorem joined_7 : Excludes 14309339 16406491 :=
  (join (join (join (join (join block_224 block_225) (join block_226 block_227)) (join (join block_228 block_229) (join block_230 block_231))) (join (join (join block_232 block_233) (join block_234 block_235)) (join (join block_236 block_237) (join block_238 block_239)))) (join (join (join (join block_240 block_241) (join block_242 block_243)) (join (join block_244 block_245) (join block_246 block_247))) (join (join (join block_248 block_249) (join block_250 block_251)) (join (join block_252 block_253) (join block_254 block_255)))))

private theorem joined_8 : Excludes 16406491 18503643 :=
  (join (join (join (join (join block_256 block_257) (join block_258 block_259)) (join (join block_260 block_261) (join block_262 block_263))) (join (join (join block_264 block_265) (join block_266 block_267)) (join (join block_268 block_269) (join block_270 block_271)))) (join (join (join (join block_272 block_273) (join block_274 block_275)) (join (join block_276 block_277) (join block_278 block_279))) (join (join (join block_280 block_281) (join block_282 block_283)) (join (join block_284 block_285) (join block_286 block_287)))))

private theorem joined_9 : Excludes 18503643 20600795 :=
  (join (join (join (join (join block_288 block_289) (join block_290 block_291)) (join (join block_292 block_293) (join block_294 block_295))) (join (join (join block_296 block_297) (join block_298 block_299)) (join (join block_300 block_301) (join block_302 block_303)))) (join (join (join (join block_304 block_305) (join block_306 block_307)) (join (join block_308 block_309) (join block_310 block_311))) (join (join (join block_312 block_313) (join block_314 block_315)) (join (join block_316 block_317) (join block_318 block_319)))))

private theorem joined_10 : Excludes 20600795 22697947 :=
  (join (join (join (join (join block_320 block_321) (join block_322 block_323)) (join (join block_324 block_325) (join block_326 block_327))) (join (join (join block_328 block_329) (join block_330 block_331)) (join (join block_332 block_333) (join block_334 block_335)))) (join (join (join (join block_336 block_337) (join block_338 block_339)) (join (join block_340 block_341) (join block_342 block_343))) (join (join (join block_344 block_345) (join block_346 block_347)) (join (join block_348 block_349) (join block_350 block_351)))))

private theorem joined_11 : Excludes 22697947 24795099 :=
  (join (join (join (join (join block_352 block_353) (join block_354 block_355)) (join (join block_356 block_357) (join block_358 block_359))) (join (join (join block_360 block_361) (join block_362 block_363)) (join (join block_364 block_365) (join block_366 block_367)))) (join (join (join (join block_368 block_369) (join block_370 block_371)) (join (join block_372 block_373) (join block_374 block_375))) (join (join (join block_376 block_377) (join block_378 block_379)) (join (join block_380 block_381) (join block_382 block_383)))))

private theorem joined_12 : Excludes 24795099 26892251 :=
  (join (join (join (join (join block_384 block_385) (join block_386 block_387)) (join (join block_388 block_389) (join block_390 block_391))) (join (join (join block_392 block_393) (join block_394 block_395)) (join (join block_396 block_397) (join block_398 block_399)))) (join (join (join (join block_400 block_401) (join block_402 block_403)) (join (join block_404 block_405) (join block_406 block_407))) (join (join (join block_408 block_409) (join block_410 block_411)) (join (join block_412 block_413) (join block_414 block_415)))))

private theorem joined_13 : Excludes 26892251 27750028 :=
  (join (join (join block_416 (join block_417 block_418)) (join (join block_419 block_420) (join block_421 block_422))) (join (join block_423 (join block_424 block_425)) (join (join block_426 block_427) (join block_428 block_429))))

private theorem full_range : Excludes 1 27750028 :=
  (join (join (join joined_0 (join joined_1 joined_2)) (join (join joined_3 joined_4) (join joined_5 joined_6))) (join (join joined_7 (join joined_8 joined_9)) (join (join joined_10 joined_11) (join joined_12 joined_13))))

theorem wheel_prefix_exclusion {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 27750027) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := full_range t lo (by omega)

#print axioms wheel_prefix_exclusion
end W49.LowerWheelCover
