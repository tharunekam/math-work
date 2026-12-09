import TenFactorMaskAllBounds
import FiniteCoverBitsetSingletons

namespace A154258.TenFactorCertificate

open FiniteCoverCertificates FiniteCoverBitsets

set_option maxRecDepth 65000
set_option maxHeartbeats 0

#print axioms masks_bounded

def labelBits3 : Nat := 0x7

theorem label_bits_3 :
    positions 5148 labelBits3 =
      (Finset.range 5148).filter (fun choice => labels choice = (3 : Int)) := by
  decide +kernel

#print axioms label_bits_3

def labelBits5 : Nat := 0x78

theorem label_bits_5 :
    positions 5148 labelBits5 =
      (Finset.range 5148).filter (fun choice => labels choice = (5 : Int)) := by
  decide +kernel

#print axioms label_bits_5

def labelBits7 : Nat := 0xf80

theorem label_bits_7 :
    positions 5148 labelBits7 =
      (Finset.range 5148).filter (fun choice => labels choice = (7 : Int)) := by
  decide +kernel

#print axioms label_bits_7

def labelBits11 : Nat := 0x1ff000

theorem label_bits_11 :
    positions 5148 labelBits11 =
      (Finset.range 5148).filter (fun choice => labels choice = (11 : Int)) := by
  decide +kernel

#print axioms label_bits_11

def labelBits13 : Nat := 0x7fe00000

theorem label_bits_13 :
    positions 5148 labelBits13 =
      (Finset.range 5148).filter (fun choice => labels choice = (13 : Int)) := by
  decide +kernel

#print axioms label_bits_13

def labelBits17 : Nat := 0xfff80000000

theorem label_bits_17 :
    positions 5148 labelBits17 =
      (Finset.range 5148).filter (fun choice => labels choice = (17 : Int)) := by
  decide +kernel

#print axioms label_bits_17

def labelBits19 : Nat := 0x7ff00000000000

theorem label_bits_19 :
    positions 5148 labelBits19 =
      (Finset.range 5148).filter (fun choice => labels choice = (19 : Int)) := by
  decide +kernel

#print axioms label_bits_19

def labelBits23 : Nat := 0x3ffff80000000000000

theorem label_bits_23 :
    positions 5148 labelBits23 =
      (Finset.range 5148).filter (fun choice => labels choice = (23 : Int)) := by
  decide +kernel

#print axioms label_bits_23

def labelBits29 : Nat := 0xfffc000000000000000000

theorem label_bits_29 :
    positions 5148 labelBits29 =
      (Finset.range 5148).filter (fun choice => labels choice = (29 : Int)) := by
  decide +kernel

#print axioms label_bits_29

def labelBits31 : Nat := 0xffffff0000000000000000000000

theorem label_bits_31 :
    positions 5148 labelBits31 =
      (Finset.range 5148).filter (fun choice => labels choice = (31 : Int)) := by
  decide +kernel

#print axioms label_bits_31

def labelBits41 : Nat := 0x1fffff0000000000000000000000000000000000

theorem label_bits_41 :
    positions 5148 labelBits41 =
      (Finset.range 5148).filter (fun choice => labels choice = (41 : Int)) := by
  decide +kernel

#print axioms label_bits_41

def labelBits47 : Nat := 0x7fffe0000000000000000000000000000000000000000000000

theorem label_bits_47 :
    positions 5148 labelBits47 =
      (Finset.range 5148).filter (fun choice => labels choice = (47 : Int)) := by
  decide +kernel

#print axioms label_bits_47

def labelBits61 : Nat := 0xffffff0000000000000000000000000000000000000000000000000000000000000000000000

theorem label_bits_61 :
    positions 5148 labelBits61 =
      (Finset.range 5148).filter (fun choice => labels choice = (61 : Int)) := by
  decide +kernel

#print axioms label_bits_61

def labelBits107 : Nat := 0xfffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem label_bits_107 :
    positions 5148 labelBits107 =
      (Finset.range 5148).filter (fun choice => labels choice = (107 : Int)) := by
  decide +kernel

#print axioms label_bits_107

def labelBits1103 : Nat := 0xfffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem label_bits_1103 :
    positions 5148 labelBits1103 =
      (Finset.range 5148).filter (fun choice => labels choice = (1103 : Int)) := by
  decide +kernel

#print axioms label_bits_1103

def labelBits2521 : Nat := 0x3ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem label_bits_2521 :
    positions 5148 labelBits2521 =
      (Finset.range 5148).filter (fun choice => labels choice = (2521 : Int)) := by
  decide +kernel

#print axioms label_bits_2521

def maskBits0 : Nat := 0x29c629c629c629c629c629c629c629c629c629c629c629c629c629c629c629d1
def singleBits0 : Nat := 0x1

theorem mask_bits_0 : positions 255 maskBits0 = masks 0 := by
  decide +kernel

theorem single_bits_0 : positions 5148 singleBits0 = {0} := by
  change positions 5148 (2 ^ 0) = {0}
  exact positions_two_pow 5148 0 (by decide)

#print axioms mask_bits_0
#print axioms single_bits_0

def maskBits1 : Nat := 0x1431943194319431943194319431943194319431943194319431943194319426
def singleBits1 : Nat := 0x2

theorem mask_bits_1 : positions 255 maskBits1 = masks 1 := by
  decide +kernel

theorem single_bits_1 : positions 5148 singleBits1 = {1} := by
  change positions 5148 (2 ^ 1) = {1}
  exact positions_two_pow 5148 1 (by decide)

#print axioms mask_bits_1
#print axioms single_bits_1

def maskBits2 : Nat := 0x4208420842084208420842084208420842084208420842084208420842084208
def singleBits2 : Nat := 0x4

theorem mask_bits_2 : positions 255 maskBits2 = masks 2 := by
  decide +kernel

theorem single_bits_2 : positions 5148 singleBits2 = {2} := by
  change positions 5148 (2 ^ 2) = {2}
  exact positions_two_pow 5148 2 (by decide)

#print axioms mask_bits_2
#print axioms single_bits_2

def maskBits3 : Nat := 0x3410a004803410a004803410a004803410a004803410a004803410a0048023
def singleBits3 : Nat := 0x8

theorem mask_bits_3 : positions 255 maskBits3 = masks 3 := by
  decide +kernel

theorem single_bits_3 : positions 5148 singleBits3 = {3} := by
  change positions 5148 (2 ^ 3) = {3}
  exact positions_two_pow 5148 3 (by decide)

#print axioms mask_bits_3
#print axioms single_bits_3

def maskBits4 : Nat := 0x308984542230898454223089845422308984542230898454223089845422308c
def singleBits4 : Nat := 0x10

theorem mask_bits_4 : positions 255 maskBits4 = masks 4 := by
  decide +kernel

theorem single_bits_4 : positions 5148 singleBits4 = {4} := by
  change positions 5148 (2 ^ 4) = {4}
  exact positions_two_pow 5148 4 (by decide)

#print axioms mask_bits_4
#print axioms single_bits_4

def maskBits5 : Nat := 0x4542230898454223089845422308984542230898454223089845422308984540
def singleBits5 : Nat := 0x20

theorem mask_bits_5 : positions 255 maskBits5 = masks 5 := by
  decide +kernel

theorem single_bits_5 : positions 5148 singleBits5 = {5} := by
  change positions 5148 (2 ^ 5) = {5}
  exact positions_two_pow 5148 5 (by decide)

#print axioms mask_bits_5
#print axioms single_bits_5

def maskBits6 : Nat := 0xa004803410a004803410a004803410a004803410a004803410a004803410a00
def singleBits6 : Nat := 0x40

theorem mask_bits_6 : positions 255 maskBits6 = masks 6 := by
  decide +kernel

theorem single_bits_6 : positions 5148 singleBits6 = {6} := by
  change positions 5148 (2 ^ 6) = {6}
  exact positions_two_pow 5148 6 (by decide)

#print axioms mask_bits_6
#print axioms single_bits_6

def maskBits7 : Nat := 0xb0340580b0340580b0340580b0340580b0340580b0340580b0340580b03411
def singleBits7 : Nat := 0x80

theorem mask_bits_7 : positions 255 maskBits7 = masks 7 := by
  decide +kernel

theorem single_bits_7 : positions 5148 singleBits7 = {7} := by
  change positions 5148 (2 ^ 7) = {7}
  exact positions_two_pow 5148 7 (by decide)

#print axioms mask_bits_7
#print axioms single_bits_7

def maskBits8 : Nat := 0x1000001010000010100000101000001010000010100000101000001010000002
def singleBits8 : Nat := 0x100

theorem mask_bits_8 : positions 255 maskBits8 = masks 8 := by
  decide +kernel

theorem single_bits_8 : positions 5148 singleBits8 = {8} := by
  change positions 5148 (2 ^ 8) = {8}
  exact positions_two_pow 5148 8 (by decide)

#print axioms mask_bits_8
#print axioms single_bits_8

def maskBits9 : Nat := 0x244588a2244588a2244588a2244588a2244588a2244588a2244588a2244588a4
def singleBits9 : Nat := 0x200

theorem mask_bits_9 : positions 255 maskBits9 = masks 9 := by
  decide +kernel

theorem single_bits_9 : positions 5148 singleBits9 = {9} := by
  change positions 5148 (2 ^ 9) = {9}
  exact positions_two_pow 5148 9 (by decide)

#print axioms mask_bits_9
#print axioms single_bits_9

def maskBits10 : Nat := 0x4208420842084208420842084208420842084208420842084208420842084208
def singleBits10 : Nat := 0x400

theorem mask_bits_10 : positions 255 maskBits10 = masks 10 := by
  decide +kernel

theorem single_bits_10 : positions 5148 singleBits10 = {10} := by
  change positions 5148 (2 ^ 10) = {10}
  exact positions_two_pow 5148 10 (by decide)

#print axioms mask_bits_10
#print axioms single_bits_10

def maskBits11 : Nat := 0x902014009020140090201400902014009020140090201400902014009020140
def singleBits11 : Nat := 0x800

theorem mask_bits_11 : positions 255 maskBits11 = masks 11 := by
  decide +kernel

theorem single_bits_11 : positions 5148 singleBits11 = {11} := by
  change positions 5148 (2 ^ 11) = {11}
  exact positions_two_pow 5148 11 (by decide)

#print axioms mask_bits_11
#print axioms single_bits_11

def maskBits12 : Nat := 0x4002000800400200080040020008004002000800400200080040020008001
def singleBits12 : Nat := 0x1000

theorem mask_bits_12 : positions 255 maskBits12 = masks 12 := by
  decide +kernel

theorem single_bits_12 : positions 5148 singleBits12 = {12} := by
  change positions 5148 (2 ^ 12) = {12}
  exact positions_two_pow 5148 12 (by decide)

#print axioms mask_bits_12
#print axioms single_bits_12

def maskBits13 : Nat := 0x4412300880441230088044123008804412300880441230088044123008804402
def singleBits13 : Nat := 0x2000

theorem mask_bits_13 : positions 255 maskBits13 = masks 13 := by
  decide +kernel

theorem single_bits_13 : positions 5148 singleBits13 = {13} := by
  change positions 5148 (2 ^ 13) = {13}
  exact positions_two_pow 5148 13 (by decide)

#print axioms mask_bits_13
#print axioms single_bits_13

def maskBits14 : Nat := 0x2800c016102800c016102800c016102800c016102800c016102800c01610284
def singleBits14 : Nat := 0x4000

theorem mask_bits_14 : positions 255 maskBits14 = masks 14 := by
  decide +kernel

theorem single_bits_14 : positions 5148 singleBits14 = {14} := by
  change positions 5148 (2 ^ 14) = {14}
  exact positions_two_pow 5148 14 (by decide)

#print axioms mask_bits_14
#print axioms single_bits_14

def maskBits15 : Nat := 0x8004002000800400200080040020008004002000800400200080040020008
def singleBits15 : Nat := 0x8000

theorem mask_bits_15 : positions 255 maskBits15 = masks 15 := by
  decide +kernel

theorem single_bits_15 : positions 5148 singleBits15 = {15} := by
  change positions 5148 (2 ^ 15) = {15}
  exact positions_two_pow 5148 15 (by decide)

#print axioms mask_bits_15
#print axioms single_bits_15

def maskBits16 : Nat := 0x20008004002000800400200080040020008004002000800400200080040020
def singleBits16 : Nat := 0x10000

theorem mask_bits_16 : positions 255 maskBits16 = masks 16 := by
  decide +kernel

theorem single_bits_16 : positions 5148 singleBits16 = {16} := by
  change positions 5148 (2 ^ 16) = {16}
  exact positions_two_pow 5148 16 (by decide)

#print axioms mask_bits_16
#print axioms single_bits_16

def maskBits17 : Nat := 0x40020018004002001800400200180040020018004002001800400200180040
def singleBits17 : Nat := 0x20000

theorem mask_bits_17 : positions 255 maskBits17 = masks 17 := by
  decide +kernel

theorem single_bits_17 : positions 5148 singleBits17 = {17} := by
  change positions 5148 (2 ^ 17) = {17}
  exact positions_two_pow 5148 17 (by decide)

#print axioms mask_bits_17
#print axioms single_bits_17

def maskBits19 : Nat := 0x800400200080040020008004002000800400200080040020008004002000800
def singleBits19 : Nat := 0x80000

theorem mask_bits_19 : positions 255 maskBits19 = masks 19 := by
  decide +kernel

theorem single_bits_19 : positions 5148 singleBits19 = {19} := by
  change positions 5148 (2 ^ 19) = {19}
  exact positions_two_pow 5148 19 (by decide)

#print axioms mask_bits_19
#print axioms single_bits_19

def maskBits20 : Nat := 0x3001801400300180140030018014003001801400300180140030018014003000
def singleBits20 : Nat := 0x100000

theorem mask_bits_20 : positions 255 maskBits20 = masks 20 := by
  decide +kernel

theorem single_bits_20 : positions 5148 singleBits20 = {20} := by
  change positions 5148 (2 ^ 20) = {20}
  exact positions_two_pow 5148 20 (by decide)

#print axioms mask_bits_20
#print axioms single_bits_20

def maskBits21 : Nat := 0x60000c0002800060000c0002800060000c0002800060000c00028000600009
def singleBits21 : Nat := 0x200000

theorem mask_bits_21 : positions 255 maskBits21 = masks 21 := by
  decide +kernel

theorem single_bits_21 : positions 5148 singleBits21 = {21} := by
  change positions 5148 (2 ^ 21) = {21}
  exact positions_two_pow 5148 21 (by decide)

#print axioms mask_bits_21
#print axioms single_bits_21

def maskBits23 : Nat := 0x40002800060000c0002800060000c0002800060000c0002800060000c0002814
def singleBits23 : Nat := 0x800000

theorem mask_bits_23 : positions 255 maskBits23 = masks 23 := by
  decide +kernel

theorem single_bits_23 : positions 5148 singleBits23 = {23} := by
  change positions 5148 (2 ^ 23) = {23}
  exact positions_two_pow 5148 23 (by decide)

#print axioms mask_bits_23
#print axioms single_bits_23

def maskBits24 : Nat := 0x80102000140000801020001400008010200014000080102000140000801020
def singleBits24 : Nat := 0x1000000

theorem mask_bits_24 : positions 255 maskBits24 = masks 24 := by
  decide +kernel

theorem single_bits_24 : positions 5148 singleBits24 = {24} := by
  change positions 5148 (2 ^ 24) = {24}
  exact positions_two_pow 5148 24 (by decide)

#print axioms mask_bits_24
#print axioms single_bits_24

def maskBits25 : Nat := 0x2200044000880022000440008800220004400088002200044000880022000440
def singleBits25 : Nat := 0x2000000

theorem mask_bits_25 : positions 255 maskBits25 = masks 25 := by
  decide +kernel

theorem single_bits_25 : positions 5148 singleBits25 = {25} := by
  change positions 5148 (2 ^ 25) = {25}
  exact positions_two_pow 5148 25 (by decide)

#print axioms mask_bits_25
#print axioms single_bits_25

def maskBits27 : Nat := 0x1800030001400018000300014000180003000140001800030001400018000300
def singleBits27 : Nat := 0x8000000

theorem mask_bits_27 : positions 255 maskBits27 = masks 27 := by
  decide +kernel

theorem single_bits_27 : positions 5148 singleBits27 = {27} := by
  change positions 5148 (2 ^ 27) = {27}
  exact positions_two_pow 5148 27 (by decide)

#print axioms mask_bits_27
#print axioms single_bits_27

def maskBits30 : Nat := 0x14000180003000140001800030001400018000300014000180003000140000
def singleBits30 : Nat := 0x40000000

theorem mask_bits_30 : positions 255 maskBits30 = masks 30 := by
  decide +kernel

theorem single_bits_30 : positions 5148 singleBits30 = {30} := by
  change positions 5148 (2 ^ 30) = {30}
  exact positions_two_pow 5148 30 (by decide)

#print axioms mask_bits_30
#print axioms single_bits_30

def maskBits32 : Nat := 0x2210102210102210102210102210102210102210102210102210102210102202
def singleBits32 : Nat := 0x100000000

theorem mask_bits_32 : positions 255 maskBits32 = masks 32 := by
  decide +kernel

theorem single_bits_32 : positions 5148 singleBits32 = {32} := by
  change positions 5148 (2 ^ 32) = {32}
  exact positions_two_pow 5148 32 (by decide)

#print axioms mask_bits_32
#print axioms single_bits_32

def maskBits37 : Nat := 0x102210102210102210102210102210102210102210102210102210102210100
def singleBits37 : Nat := 0x2000000000

theorem mask_bits_37 : positions 255 maskBits37 = masks 37 := by
  decide +kernel

theorem single_bits_37 : positions 5148 singleBits37 = {37} := by
  change positions 5148 (2 ^ 37) = {37}
  exact positions_two_pow 5148 37 (by decide)

#print axioms mask_bits_37
#print axioms single_bits_37

def maskBits39 : Nat := 0x1800001800001800001800001800001800001800001800001800001800001800
def singleBits39 : Nat := 0x8000000000

theorem mask_bits_39 : positions 255 maskBits39 = masks 39 := by
  decide +kernel

theorem single_bits_39 : positions 5148 singleBits39 = {39} := by
  change positions 5148 (2 ^ 39) = {39}
  exact positions_two_pow 5148 39 (by decide)

#print axioms mask_bits_39
#print axioms single_bits_39

def maskBits43 : Nat := 0x1800001800001800001800001800001800001800001800001800001800000
def singleBits43 : Nat := 0x80000000000

theorem mask_bits_43 : positions 255 maskBits43 = masks 43 := by
  decide +kernel

theorem single_bits_43 : positions 5148 singleBits43 = {43} := by
  change positions 5148 (2 ^ 43) = {43}
  exact positions_two_pow 5148 43 (by decide)

#print axioms mask_bits_43
#print axioms single_bits_43

def maskBits45 : Nat := 0x10100010100010100010100010100010100010100010100010100010100002
def singleBits45 : Nat := 0x200000000000

theorem mask_bits_45 : positions 255 maskBits45 = masks 45 := by
  decide +kernel

theorem single_bits_45 : positions 5148 singleBits45 = {45} := by
  change positions 5148 (2 ^ 45) = {45}
  exact positions_two_pow 5148 45 (by decide)

#print axioms mask_bits_45
#print axioms single_bits_45

def maskBits46 : Nat := 0x400040400040400040400040400040400040400040400040400040400040404
def singleBits46 : Nat := 0x400000000000

theorem mask_bits_46 : positions 255 maskBits46 = masks 46 := by
  decide +kernel

theorem single_bits_46 : positions 5148 singleBits46 = {46} := by
  change positions 5148 (2 ^ 46) = {46}
  exact positions_two_pow 5148 46 (by decide)

#print axioms mask_bits_46
#print axioms single_bits_46

def maskBits47 : Nat := 0x8a20008a20008a20008a20008a20008a20008a20008a20008a20008a200088
def singleBits47 : Nat := 0x800000000000

theorem mask_bits_47 : positions 255 maskBits47 = masks 47 := by
  decide +kernel

theorem single_bits_47 : positions 5148 singleBits47 = {47} := by
  change positions 5148 (2 ^ 47) = {47}
  exact positions_two_pow 5148 47 (by decide)

#print axioms mask_bits_47
#print axioms single_bits_47

def maskBits48 : Nat := 0x100010100010100010100010100010100010100010100010100010100010110
def singleBits48 : Nat := 0x1000000000000

theorem mask_bits_48 : positions 255 maskBits48 = masks 48 := by
  decide +kernel

theorem single_bits_48 : positions 5148 singleBits48 = {48} := by
  change positions 5148 (2 ^ 48) = {48}
  exact positions_two_pow 5148 48 (by decide)

#print axioms mask_bits_48
#print axioms single_bits_48

def maskBits49 : Nat := 0x21800021800021800021800021800021800021800021800021800021800020
def singleBits49 : Nat := 0x2000000000000

theorem mask_bits_49 : positions 255 maskBits49 = masks 49 := by
  decide +kernel

theorem single_bits_49 : positions 5148 singleBits49 = {49} := by
  change positions 5148 (2 ^ 49) = {49}
  exact positions_two_pow 5148 49 (by decide)

#print axioms mask_bits_49
#print axioms single_bits_49

def maskBits50 : Nat := 0x40400040400040400040400040400040400040400040400040400040400040
def singleBits50 : Nat := 0x4000000000000

theorem mask_bits_50 : positions 255 maskBits50 = masks 50 := by
  decide +kernel

theorem single_bits_50 : positions 5148 singleBits50 = {50} := by
  change positions 5148 (2 ^ 50) = {50}
  exact positions_two_pow 5148 50 (by decide)

#print axioms mask_bits_50
#print axioms single_bits_50

def maskBits51 : Nat := 0x200080200080200080200080200080200080200080200080200080200080200
def singleBits51 : Nat := 0x8000000000000

theorem mask_bits_51 : positions 255 maskBits51 = masks 51 := by
  decide +kernel

theorem single_bits_51 : positions 5148 singleBits51 = {51} := by
  change positions 5148 (2 ^ 51) = {51}
  exact positions_two_pow 5148 51 (by decide)

#print axioms mask_bits_51
#print axioms single_bits_51

def maskBits52 : Nat := 0x1800021800021800021800021800021800021800021800021800021800021800
def singleBits52 : Nat := 0x10000000000000

theorem mask_bits_52 : positions 255 maskBits52 = masks 52 := by
  decide +kernel

theorem single_bits_52 : positions 5148 singleBits52 = {52} := by
  change positions 5148 (2 ^ 52) = {52}
  exact positions_two_pow 5148 52 (by decide)

#print axioms mask_bits_52
#print axioms single_bits_52

def maskBits56 : Nat := 0x1008001010080010100800101008001010080010100800101008001010080002
def singleBits56 : Nat := 0x100000000000000

theorem mask_bits_56 : positions 255 maskBits56 = masks 56 := by
  decide +kernel

theorem single_bits_56 : positions 5148 singleBits56 = {56} := by
  change positions 5148 (2 ^ 56) = {56}
  exact positions_two_pow 5148 56 (by decide)

#print axioms mask_bits_56
#print axioms single_bits_56

def maskBits57 : Nat := 0x400000004000000040000000400000004000000040000000400000004000004
def singleBits57 : Nat := 0x200000000000000

theorem mask_bits_57 : positions 255 maskBits57 = masks 57 := by
  decide +kernel

theorem single_bits_57 : positions 5148 singleBits57 = {57} := by
  change positions 5148 (2 ^ 57) = {57}
  exact positions_two_pow 5148 57 (by decide)

#print axioms mask_bits_57
#print axioms single_bits_57

def maskBits58 : Nat := 0x90100800901008009010080090100800901008009010080090100800901008
def singleBits58 : Nat := 0x400000000000000

theorem mask_bits_58 : positions 255 maskBits58 = masks 58 := by
  decide +kernel

theorem single_bits_58 : positions 5148 singleBits58 = {58} := by
  change positions 5148 (2 ^ 58) = {58}
  exact positions_two_pow 5148 58 (by decide)

#print axioms mask_bits_58
#print axioms single_bits_58

def maskBits59 : Nat := 0x280000002800000028000000280000002800000028000000280000002810
def singleBits59 : Nat := 0x800000000000000

theorem mask_bits_59 : positions 255 maskBits59 = masks 59 := by
  decide +kernel

theorem single_bits_59 : positions 5148 singleBits59 = {59} := by
  change positions 5148 (2 ^ 59) = {59}
  exact positions_two_pow 5148 59 (by decide)

#print axioms mask_bits_59
#print axioms single_bits_59

def maskBits63 : Nat := 0x100010001000100010001000100010001000100010001000100010001000100
def singleBits63 : Nat := 0x8000000000000000

theorem mask_bits_63 : positions 255 maskBits63 = masks 63 := by
  decide +kernel

theorem single_bits_63 : positions 5148 singleBits63 = {63} := by
  change positions 5148 (2 ^ 63) = {63}
  exact positions_two_pow 5148 63 (by decide)

#print axioms mask_bits_63
#print axioms single_bits_63

def maskBits64 : Nat := 0x60000000600000006000000060000000600000006000000060000000600
def singleBits64 : Nat := 0x10000000000000000

theorem mask_bits_64 : positions 255 maskBits64 = masks 64 := by
  decide +kernel

theorem single_bits_64 : positions 5148 singleBits64 = {64} := by
  change positions 5148 (2 ^ 64) = {64}
  exact positions_two_pow 5148 64 (by decide)

#print axioms mask_bits_64
#print axioms single_bits_64

def maskBits66 : Nat := 0x1800000018000000180000001800000018000000180000001800000018000
def singleBits66 : Nat := 0x40000000000000000

theorem mask_bits_66 : positions 255 maskBits66 = masks 66 := by
  decide +kernel

theorem single_bits_66 : positions 5148 singleBits66 = {66} := by
  change positions 5148 (2 ^ 66) = {66}
  exact positions_two_pow 5148 66 (by decide)

#print axioms mask_bits_66
#print axioms single_bits_66

def maskBits68 : Nat := 0x4004000040040000400400004004000040040000400400004004000040040000
def singleBits68 : Nat := 0x100000000000000000

theorem mask_bits_68 : positions 255 maskBits68 = masks 68 := by
  decide +kernel

theorem single_bits_68 : positions 5148 singleBits68 = {68} := by
  change positions 5148 (2 ^ 68) = {68}
  exact positions_two_pow 5148 68 (by decide)

#print axioms mask_bits_68
#print axioms single_bits_68

def maskBits69 : Nat := 0x220000002200000022000000220000002200000022000000220000002200000
def singleBits69 : Nat := 0x200000000000000000

theorem mask_bits_69 : positions 255 maskBits69 = masks 69 := by
  decide +kernel

theorem single_bits_69 : positions 5148 singleBits69 = {69} := by
  change positions 5148 (2 ^ 69) = {69}
  exact positions_two_pow 5148 69 (by decide)

#print axioms mask_bits_69
#print axioms single_bits_69

def maskBits73 : Nat := 0x180000001800000018000000180000001800000018000000180000000
def singleBits73 : Nat := 0x2000000000000000000

theorem mask_bits_73 : positions 255 maskBits73 = masks 73 := by
  decide +kernel

theorem single_bits_73 : positions 5148 singleBits73 = {73} := by
  change positions 5148 (2 ^ 73) = {73}
  exact positions_two_pow 5148 73 (by decide)

#print axioms mask_bits_73
#print axioms single_bits_73

def maskBits75 : Nat := 0x4000081012000040000810120000400008101200004000081012000040000802
def singleBits75 : Nat := 0x8000000000000000000

theorem mask_bits_75 : positions 255 maskBits75 = masks 75 := by
  decide +kernel

theorem single_bits_75 : positions 5148 singleBits75 = {75} := by
  change positions 5148 (2 ^ 75) = {75}
  exact positions_two_pow 5148 75 (by decide)

#print axioms mask_bits_75
#print axioms single_bits_75

def maskBits78 : Nat := 0x82002040040800820020400408008200204004080082002040040800820030
def singleBits78 : Nat := 0x40000000000000000000

theorem mask_bits_78 : positions 255 maskBits78 = masks 78 := by
  decide +kernel

theorem single_bits_78 : positions 5148 singleBits78 = {78} := by
  change positions 5148 (2 ^ 78) = {78}
  exact positions_two_pow 5148 78 (by decide)

#print axioms mask_bits_78
#print axioms single_bits_78

def maskBits87 : Nat := 0x14000180003000140001800030001400018000300014000180003000140000
def singleBits87 : Nat := 0x8000000000000000000000

theorem mask_bits_87 : positions 255 maskBits87 = masks 87 := by
  decide +kernel

theorem single_bits_87 : positions 5148 singleBits87 = {87} := by
  change positions 5148 (2 ^ 87) = {87}
  exact positions_two_pow 5148 87 (by decide)

#print axioms mask_bits_87
#print axioms single_bits_87

def maskBits89 : Nat := 0x810100000081010000008101000000810100000081010000008101000000802
def singleBits89 : Nat := 0x20000000000000000000000

theorem mask_bits_89 : positions 255 maskBits89 = masks 89 := by
  decide +kernel

theorem single_bits_89 : positions 5148 singleBits89 = {89} := by
  change positions 5148 (2 ^ 89) = {89}
  exact positions_two_pow 5148 89 (by decide)

#print axioms mask_bits_89
#print axioms single_bits_89

def maskBits95 : Nat := 0x4100010020410001002041000100204100010020410001002041000100204100
def singleBits95 : Nat := 0x800000000000000000000000

theorem mask_bits_95 : positions 255 maskBits95 = masks 95 := by
  decide +kernel

theorem single_bits_95 : positions 5148 singleBits95 = {95} := by
  change positions 5148 (2 ^ 95) = {95}
  exact positions_two_pow 5148 95 (by decide)

#print axioms mask_bits_95
#print axioms single_bits_95

def maskBits97 : Nat := 0x1002201000100220100010022010001002201000100220100010022010001000
def singleBits97 : Nat := 0x2000000000000000000000000

theorem mask_bits_97 : positions 255 maskBits97 = masks 97 := by
  decide +kernel

theorem single_bits_97 : positions 5148 singleBits97 = {97} := by
  change positions 5148 (2 ^ 97) = {97}
  exact positions_two_pow 5148 97 (by decide)

#print axioms mask_bits_97
#print axioms single_bits_97

def maskBits100 : Nat := 0x8301000000830100000083010000008301000000830100000083010000
def singleBits100 : Nat := 0x10000000000000000000000000

theorem mask_bits_100 : positions 255 maskBits100 = masks 100 := by
  decide +kernel

theorem single_bits_100 : positions 5148 singleBits100 = {100} := by
  change positions 5148 (2 ^ 100) = {100}
  exact positions_two_pow 5148 100 (by decide)

#print axioms mask_bits_100
#print axioms single_bits_100

def maskBits103 : Nat := 0x18000000001800000000180000000018000000001800000000180000
def singleBits103 : Nat := 0x80000000000000000000000000

theorem mask_bits_103 : positions 255 maskBits103 = masks 103 := by
  decide +kernel

theorem single_bits_103 : positions 5148 singleBits103 = {103} := by
  change positions 5148 (2 ^ 103) = {103}
  exact positions_two_pow 5148 103 (by decide)

#print axioms mask_bits_103
#print axioms single_bits_103

def maskBits138 : Nat := 0x40000008000002000000400000080000020000004000000800000200004
def singleBits138 : Nat := 0x40000000000000000000000000000000000

theorem mask_bits_138 : positions 255 maskBits138 = masks 138 := by
  decide +kernel

theorem single_bits_138 : positions 5148 singleBits138 = {138} := by
  change positions 5148 (2 ^ 138) = {138}
  exact positions_two_pow 5148 138 (by decide)

#print axioms mask_bits_138
#print axioms single_bits_138

def maskBits139 : Nat := 0x8000002000000400000080000020000004000000800000200000040000008
def singleBits139 : Nat := 0x80000000000000000000000000000000000

theorem mask_bits_139 : positions 255 maskBits139 = masks 139 := by
  decide +kernel

theorem single_bits_139 : positions 5148 singleBits139 = {139} := by
  change positions 5148 (2 ^ 139) = {139}
  exact positions_two_pow 5148 139 (by decide)

#print axioms mask_bits_139
#print axioms single_bits_139

def maskBits141 : Nat := 0x20000004001010800000200000040010108000002000000400101080000020
def singleBits141 : Nat := 0x200000000000000000000000000000000000

theorem mask_bits_141 : positions 255 maskBits141 = masks 141 := by
  decide +kernel

theorem single_bits_141 : positions 5148 singleBits141 = {141} := by
  change positions 5148 (2 ^ 141) = {141}
  exact positions_two_pow 5148 141 (by decide)

#print axioms mask_bits_141
#print axioms single_bits_141

def maskBits144 : Nat := 0x200000040000008000002000000400000080000020000004000000800000200
def singleBits144 : Nat := 0x1000000000000000000000000000000000000

theorem mask_bits_144 : positions 255 maskBits144 = masks 144 := by
  decide +kernel

theorem single_bits_144 : positions 5148 singleBits144 = {144} := by
  change positions 5148 (2 ^ 144) = {144}
  exact positions_two_pow 5148 144 (by decide)

#print axioms mask_bits_144
#print axioms single_bits_144

def maskBits145 : Nat := 0x400080081020020014004000800810200200140040008008102002001400400
def singleBits145 : Nat := 0x2000000000000000000000000000000000000

theorem mask_bits_145 : positions 255 maskBits145 = masks 145 := by
  decide +kernel

theorem single_bits_145 : positions 5148 singleBits145 = {145} := by
  change positions 5148 (2 ^ 145) = {145}
  exact positions_two_pow 5148 145 (by decide)

#print axioms mask_bits_145
#print axioms single_bits_145

def maskBits147 : Nat := 0x2000000400000180000020000004000001800000200000040000018000002000
def singleBits147 : Nat := 0x8000000000000000000000000000000000000

theorem mask_bits_147 : positions 255 maskBits147 = masks 147 := by
  decide +kernel

theorem single_bits_147 : positions 5148 singleBits147 = {147} := by
  change positions 5148 (2 ^ 147) = {147}
  exact positions_two_pow 5148 147 (by decide)

#print axioms mask_bits_147
#print axioms single_bits_147

def maskBits149 : Nat := 0x2000000400000080000020000004000000800000200000040000008000
def singleBits149 : Nat := 0x20000000000000000000000000000000000000

theorem mask_bits_149 : positions 255 maskBits149 = masks 149 := by
  decide +kernel

theorem single_bits_149 : positions 5148 singleBits149 = {149} := by
  change positions 5148 (2 ^ 149) = {149}
  exact positions_two_pow 5148 149 (by decide)

#print axioms mask_bits_149
#print axioms single_bits_149

def maskBits150 : Nat := 0x2200100440000088100022001004400000881000220010044000008810000
def singleBits150 : Nat := 0x40000000000000000000000000000000000000

theorem mask_bits_150 : positions 255 maskBits150 = masks 150 := by
  decide +kernel

theorem single_bits_150 : positions 5148 singleBits150 = {150} := by
  change positions 5148 (2 ^ 150) = {150}
  exact positions_two_pow 5148 150 (by decide)

#print axioms mask_bits_150
#print axioms single_bits_150

def maskBits153 : Nat := 0x1820000304000140800018200003040001408000182000030400014080000
def singleBits153 : Nat := 0x200000000000000000000000000000000000000

theorem mask_bits_153 : positions 255 maskBits153 = masks 153 := by
  decide +kernel

theorem single_bits_153 : positions 5148 singleBits153 = {153} := by
  change positions 5148 (2 ^ 153) = {153}
  exact positions_two_pow 5148 153 (by decide)

#print axioms mask_bits_153
#print axioms single_bits_153

def maskBits154 : Nat := 0x10000000001000000000100000000010000000001000000000100000
def singleBits154 : Nat := 0x400000000000000000000000000000000000000

theorem mask_bits_154 : positions 255 maskBits154 = masks 154 := by
  decide +kernel

theorem single_bits_154 : positions 5148 singleBits154 = {154} := by
  change positions 5148 (2 ^ 154) = {154}
  exact positions_two_pow 5148 154 (by decide)

#print axioms mask_bits_154
#print axioms single_bits_154

def maskBits156 : Nat := 0x10001000000000000000100010000000000000001000100000000
def singleBits156 : Nat := 0x1000000000000000000000000000000000000000

theorem mask_bits_156 : positions 255 maskBits156 = masks 156 := by
  decide +kernel

theorem single_bits_156 : positions 5148 singleBits156 = {156} := by
  change positions 5148 (2 ^ 156) = {156}
  exact positions_two_pow 5148 156 (by decide)

#print axioms mask_bits_156
#print axioms single_bits_156

def maskBits187 : Nat := 0x408002040008200040800204000820004080020400082000408002040008204
def singleBits187 : Nat := 0x80000000000000000000000000000000000000000000000

theorem mask_bits_187 : positions 255 maskBits187 = masks 187 := by
  decide +kernel

theorem single_bits_187 : positions 5148 singleBits187 = {187} := by
  change positions 5148 (2 ^ 187) = {187}
  exact positions_two_pow 5148 187 (by decide)

#print axioms mask_bits_187
#print axioms single_bits_187

def maskBits189 : Nat := 0x280000c000060000280000c000060000280000c000060000280000c000060
def singleBits189 : Nat := 0x200000000000000000000000000000000000000000000000

theorem mask_bits_189 : positions 255 maskBits189 = masks 189 := by
  decide +kernel

theorem single_bits_189 : positions 5148 singleBits189 = {189} := by
  change positions 5148 (2 ^ 189) = {189}
  exact positions_two_pow 5148 189 (by decide)

#print axioms mask_bits_189
#print axioms single_bits_189

def maskBits192 : Nat := 0x20000180000400002000018000040000200001800004000020000180000400
def singleBits192 : Nat := 0x1000000000000000000000000000000000000000000000000

theorem mask_bits_192 : positions 255 maskBits192 = masks 192 := by
  decide +kernel

theorem single_bits_192 : positions 5148 singleBits192 = {192} := by
  change positions 5148 (2 ^ 192) = {192}
  exact positions_two_pow 5148 192 (by decide)

#print axioms mask_bits_192
#print axioms single_bits_192

def maskBits197 : Nat := 0x1000000010000000100000001000000010000000100000001000000010000
def singleBits197 : Nat := 0x20000000000000000000000000000000000000000000000000

theorem mask_bits_197 : positions 255 maskBits197 = masks 197 := by
  decide +kernel

theorem single_bits_197 : positions 5148 singleBits197 = {197} := by
  change positions 5148 (2 ^ 197) = {197}
  exact positions_two_pow 5148 197 (by decide)

#print axioms mask_bits_197
#print axioms single_bits_197

def maskBits198 : Nat := 0x800014001020000080001400102000008000140010200000800014001020000
def singleBits198 : Nat := 0x40000000000000000000000000000000000000000000000000

theorem mask_bits_198 : positions 255 maskBits198 = masks 198 := by
  decide +kernel

theorem single_bits_198 : positions 5148 singleBits198 = {198} := by
  change positions 5148 (2 ^ 198) = {198}
  exact positions_two_pow 5148 198 (by decide)

#print axioms mask_bits_198
#print axioms single_bits_198

def maskBits199 : Nat := 0x2000088000440002200008800044000220000880004400022000088000440000
def singleBits199 : Nat := 0x80000000000000000000000000000000000000000000000000

theorem mask_bits_199 : positions 255 maskBits199 = masks 199 := by
  decide +kernel

theorem single_bits_199 : positions 5148 singleBits199 = {199} := by
  change positions 5148 (2 ^ 199) = {199}
  exact positions_two_pow 5148 199 (by decide)

#print axioms mask_bits_199
#print axioms single_bits_199

def maskBits201 : Nat := 0x140000300001800014000030000180001400003000018000140000300000
def singleBits201 : Nat := 0x200000000000000000000000000000000000000000000000000

theorem mask_bits_201 : positions 255 maskBits201 = masks 201 := by
  decide +kernel

theorem single_bits_201 : positions 5148 singleBits201 = {201} := by
  change positions 5148 (2 ^ 201) = {201}
  exact positions_two_pow 5148 201 (by decide)

#print axioms mask_bits_201
#print axioms single_bits_201

def maskBits281 : Nat := 0x310110000031011000003101100000310110000031011000003101100000302
def singleBits281 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_281 : positions 255 maskBits281 = masks 281 := by
  decide +kernel

theorem single_bits_281 : positions 5148 singleBits281 = {281} := by
  change positions 5148 (2 ^ 281) = {281}
  exact positions_two_pow 5148 281 (by decide)

#print axioms mask_bits_281
#print axioms single_bits_281

def maskBits285 : Nat := 0x20000018002000001800200000180020000018002000001800200000180020
def singleBits285 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_285 : positions 255 maskBits285 = masks 285 := by
  decide +kernel

theorem single_bits_285 : positions 5148 singleBits285 = {285} := by
  change positions 5148 (2 ^ 285) = {285}
  exact positions_two_pow 5148 285 (by decide)

#print axioms mask_bits_285
#print axioms single_bits_285

def maskBits289 : Nat := 0x1000003101100000310110000031011000003101100000310110000031011000
def singleBits289 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_289 : positions 255 maskBits289 = masks 289 := by
  decide +kernel

theorem single_bits_289 : positions 5148 singleBits289 = {289} := by
  change positions 5148 (2 ^ 289) = {289}
  exact positions_two_pow 5148 289 (by decide)

#print axioms mask_bits_289
#print axioms single_bits_289

def maskBits297 : Nat := 0x1800200000180020000018002000001800200000180020000018002000000
def singleBits297 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_297 : positions 255 maskBits297 = masks 297 := by
  decide +kernel

theorem single_bits_297 : positions 5148 singleBits297 = {297} := by
  change positions 5148 (2 ^ 297) = {297}
  exact positions_two_pow 5148 297 (by decide)

#print axioms mask_bits_297
#print axioms single_bits_297

def maskBits718 : Nat := 0x1000001100011000001100011000001100011000001100011000001100011000
def singleBits718 : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_718 : positions 255 maskBits718 = masks 718 := by
  decide +kernel

theorem single_bits_718 : positions 5148 singleBits718 = {718} := by
  change positions 5148 (2 ^ 718) = {718}
  exact positions_two_pow 5148 718 (by decide)

#print axioms mask_bits_718
#print axioms single_bits_718

def maskBits743 : Nat := 0x1800000000001800000000001800000000001800000000001800000000000
def singleBits743 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_743 : positions 255 maskBits743 = masks 743 := by
  decide +kernel

theorem single_bits_743 : positions 5148 singleBits743 = {743} := by
  change positions 5148 (2 ^ 743) = {743}
  exact positions_two_pow 5148 743 (by decide)

#print axioms mask_bits_743
#print axioms single_bits_743

def maskBits3137 : Nat := 0x1000000010000000100000001000000010000000100000001000000010000
def singleBits3137 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_3137 : positions 255 maskBits3137 = masks 3137 := by
  decide +kernel

theorem single_bits_3137 : positions 5148 singleBits3137 = {3137} := by
  change positions 5148 (2 ^ 3137) = {3137}
  exact positions_two_pow 5148 3137 (by decide)

#print axioms mask_bits_3137
#print axioms single_bits_3137

def maskBits3649 : Nat := 0x100000000000100000001000000000001000000010000000000010000
def singleBits3649 : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_3649 : positions 255 maskBits3649 = masks 3649 := by
  decide +kernel

theorem single_bits_3649 : positions 5148 singleBits3649 = {3649} := by
  change positions 5148 (2 ^ 3649) = {3649}
  exact positions_two_pow 5148 3649 (by decide)

#print axioms mask_bits_3649
#print axioms single_bits_3649

def maskBits3653 : Nat := 0x10000000001000000000100000000010000000001000000000100000
def singleBits3653 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_3653 : positions 255 maskBits3653 = masks 3653 := by
  decide +kernel

theorem single_bits_3653 : positions 5148 singleBits3653 = {3653} := by
  change positions 5148 (2 ^ 3653) = {3653}
  exact positions_two_pow 5148 3653 (by decide)

#print axioms mask_bits_3653
#print axioms single_bits_3653

def maskBits3665 : Nat := 0x10001000000000000000100010000000000000001000100000000
def singleBits3665 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask_bits_3665 : positions 255 maskBits3665 = masks 3665 := by
  decide +kernel

theorem single_bits_3665 : positions 5148 singleBits3665 = {3665} := by
  change positions 5148 (2 ^ 3665) = {3665}
  exact positions_two_pow 5148 3665 (by decide)

#print axioms mask_bits_3665
#print axioms single_bits_3665

end A154258.TenFactorCertificate
