import E128Session1a4f.Numeric.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Shard010
open E128Session1a4f.Compact



-- Source packet SHA256 ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58; exact subtree path 001111100.


def rootSystem : LinearSystem 31 := (((((((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) i)) ((-(20)))).append ((fun i => -(tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]) i)) ((-(20)))).append ((fun i => -(tab [1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]) i)) ((-(20)))).append (tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]) (20)


def normal0 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta0 : ℤ := 20

def geSystem0 : LinearSystem 32 := rootSystem.append normal0 beta0

def leSystem0 : LinearSystem 32 := rootSystem.append (fun i => -normal0 i) (-beta0)

def normal1 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1]

def beta1 : ℤ := 20

def geSystem1 : LinearSystem 33 := geSystem0.append normal1 beta1

def leSystem1 : LinearSystem 33 := geSystem0.append (fun i => -normal1 i) (-beta1)

def normal2 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta2 : ℤ := 20

def geSystem2 : LinearSystem 34 := geSystem1.append normal2 beta2

def leSystem2 : LinearSystem 34 := geSystem1.append (fun i => -normal2 i) (-beta2)

def normal3 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1]

def beta3 : ℤ := 20

def geSystem3 : LinearSystem 35 := geSystem2.append normal3 beta3

def leSystem3 : LinearSystem 35 := geSystem2.append (fun i => -normal3 i) (-beta3)

def normal4 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta4 : ℤ := 20

def geSystem4 : LinearSystem 36 := geSystem3.append normal4 beta4

def leSystem4 : LinearSystem 36 := geSystem3.append (fun i => -normal4 i) (-beta4)

def normal5 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]

def beta5 : ℤ := 20

def geSystem5 : LinearSystem 37 := geSystem4.append normal5 beta5

def leSystem5 : LinearSystem 37 := geSystem4.append (fun i => -normal5 i) (-beta5)

def normal6 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta6 : ℤ := 20

def geSystem6 : LinearSystem 38 := geSystem5.append normal6 beta6

def leSystem6 : LinearSystem 38 := geSystem5.append (fun i => -normal6 i) (-beta6)

def leaf7_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 29, 34], coeff := tab [1, 1, 1] }

def leaf7_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf7_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf7_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf7_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf7_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf7_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf7_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf7_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf7_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf7_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf7_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 29, 34], coeff := tab [1, 1, 1] }

def leaf7_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf7_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 34, 37], coeff := tab [1, 1, 1] }

def leaf7_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf7_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf7_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf7_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_low11 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 34, 37], coeff := tab [1, 1, 1] }

def leaf7_high12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_low13 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf7_high13 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_low14 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_high14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf7_low15 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_high15 : Dual 38 := { den := 2, massCoeff := 3, terms := 6, row := tab [0, 8, 11, 27, 31, 34], coeff := tab [1, 3, 1, 2, 1, 1] }

def leaf7_low16 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf7_high16 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf7_low17 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf7_high17 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf7_data : Leaf 38 := {
  den := 25586658
  productCount := 78
  products := tab [⟨1, 16, 6204192⟩, ⟨1, 25, 3546256⟩, ⟨1, 36, 639288⟩, ⟨1, 37, 2513730⟩, ⟨2, 17, 2368306⟩, ⟨2, 50, 470816⟩, ⟨4, 21, 811330⟩, ⟨4, 36, 2478272⟩, ⟨5, 21, 445416⟩, ⟨5, 28, 2506186⟩, ⟨5, 38, 1369618⟩, ⟨5, 45, 140468⟩, ⟨6, 45, 640576⟩, ⟨9, 21, 336212⟩, ⟨10, 17, 2954036⟩, ⟨10, 25, 877052⟩, ⟨10, 27, 2293172⟩, ⟨10, 30, 623552⟩, ⟨10, 43, 8160444⟩, ⟨10, 51, 655916⟩, ⟨11, 38, 2615886⟩, ⟨11, 41, 1229092⟩, ⟨11, 46, 3439760⟩, ⟨14, 14, 1033698⟩, ⟨14, 19, 350578⟩, ⟨14, 23, 1223900⟩, ⟨14, 46, 1317678⟩, ⟨14, 47, 847870⟩, ⟨15, 15, 2411408⟩, ⟨15, 21, 755858⟩, ⟨15, 22, 251102⟩, ⟨15, 24, 561820⟩, ⟨15, 38, 2428322⟩, ⟨15, 43, 864494⟩, ⟨16, 22, 194268⟩, ⟨16, 25, 1785720⟩, ⟨17, 17, 2863546⟩, ⟨17, 19, 498366⟩, ⟨17, 21, 5437942⟩, ⟨17, 40, 1860102⟩, ⟨17, 41, 3599372⟩, ⟨17, 48, 593240⟩, ⟨19, 19, 865346⟩, ⟨19, 27, 1314904⟩, ⟨19, 32, 59506⟩, ⟨19, 38, 6464864⟩, ⟨19, 47, 1224754⟩, ⟨20, 28, 755858⟩, ⟨21, 41, 4060976⟩, ⟨21, 49, 2060770⟩, ⟨21, 50, 1131240⟩, ⟨21, 51, 2686626⟩, ⟨22, 22, 5910372⟩, ⟨22, 39, 8296764⟩, ⟨22, 51, 3100234⟩, ⟨25, 25, 2737812⟩, ⟨25, 26, 1212584⟩, ⟨25, 34, 492954⟩, ⟨25, 41, 1599206⟩, ⟨28, 30, 116570⟩, ⟨28, 35, 1944200⟩, ⟨28, 40, 2060770⟩, ⟨28, 41, 2000206⟩, ⟨28, 44, 2456810⟩, ⟨30, 36, 534662⟩, ⟨30, 50, 55378⟩, ⟨36, 36, 1558780⟩, ⟨38, 42, 3652222⟩, ⟨39, 41, 3406536⟩, ⟨39, 46, 1785720⟩, ⟨40, 48, 47336⟩, ⟨41, 50, 4666062⟩, ⟨42, 48, 593240⟩, ⟨43, 45, 1114930⟩, ⟨43, 48, 471372⟩, ⟨46, 48, 262336⟩, ⟨47, 48, 259354⟩, ⟨51, 51, 1550312⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 18
  halves := tab [⟨⟨6624, 4⟩, 2253297, leaf7_low0, leaf7_high0⟩, ⟨⟨13831, 3⟩, 1541488, leaf7_low1, leaf7_high1⟩, ⟨⟨13831, 7⟩, 1149132, leaf7_low2, leaf7_high2⟩, ⟨⟨7136, 0⟩, 1358827, leaf7_low3, leaf7_high3⟩, ⟨⟨9743, 12⟩, 775156, leaf7_low4, leaf7_high4⟩, ⟨⟨3448, 7⟩, 3207458, leaf7_low5, leaf7_high5⟩, ⟨⟨9743, 4⟩, 1175207, leaf7_low6, leaf7_high6⟩, ⟨⟨7104, 4⟩, 283350, leaf7_low7, leaf7_high7⟩, ⟨⟨4803, 2⟩, 5041242, leaf7_low8, leaf7_high8⟩, ⟨⟨9246, 0⟩, 1247594, leaf7_low9, leaf7_high9⟩, ⟨⟨4743, 6⟩, 319644, leaf7_low10, leaf7_high10⟩, ⟨⟨5056, 0⟩, 1074803, leaf7_low11, leaf7_high11⟩, ⟨⟨9231, 4⟩, 168106, leaf7_low12, leaf7_high12⟩, ⟨⟨5088, 0⟩, 601451, leaf7_low13, leaf7_high13⟩, ⟨⟨11576, 2⟩, 571246, leaf7_low14, leaf7_high14⟩, ⟨⟨11294, 8⟩, 3061195, leaf7_low15, leaf7_high15⟩, ⟨⟨11324, 8⟩, 1030385, leaf7_low16, leaf7_high16⟩, ⟨⟨10552, 6⟩, 727077, leaf7_low17, leaf7_high17⟩] }

def tree7 : ProofTree 38 := .leaf leaf7_data

theorem checked7 : CheckTree geSystem6 graph tree7 := by decide +kernel

def leaf8_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf8_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf8_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 36, 37], coeff := tab [1, 1, 1] }

def leaf8_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [23, 36, 37], coeff := tab [1, 1, 1] }

def leaf8_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf8_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf8_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf8_low6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf8_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 32, 36], coeff := tab [1, 1, 1] }

def leaf8_low9 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 36, 37], coeff := tab [1, 1, 1] }

def leaf8_low13 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_high13 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_high14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_low15 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_high15 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_low16 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_high16 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf8_low17 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf8_high17 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_low18 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf8_high18 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low19 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf8_high19 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_data : Leaf 38 := {
  den := 16636605928
  productCount := 77
  products := tab [⟨0, 50, 3768195894⟩, ⟨1, 25, 4141186120⟩, ⟨1, 37, 127608444⟩, ⟨4, 15, 969046592⟩, ⟨4, 36, 769273106⟩, ⟨4, 43, 338435104⟩, ⟨5, 15, 2844206170⟩, ⟨5, 33, 236910872⟩, ⟨5, 34, 450874856⟩, ⟨6, 50, 2839625390⟩, ⟨10, 41, 3790142910⟩, ⟨11, 38, 4786622694⟩, ⟨11, 41, 1655415758⟩, ⟨11, 46, 3361705942⟩, ⟨12, 30, 861784234⟩, ⟨12, 34, 338435104⟩, ⟨12, 46, 117244656⟩, ⟨13, 51, 331494932⟩, ⟨14, 38, 105623036⟩, ⟨14, 46, 1614086068⟩, ⟨14, 47, 449061854⟩, ⟨15, 15, 819248470⟩, ⟨15, 23, 126376760⟩, ⟨15, 32, 887022868⟩, ⟨15, 38, 946856914⟩, ⟨15, 41, 312568622⟩, ⟨15, 46, 2284933974⟩, ⟨16, 22, 1529938370⟩, ⟨16, 25, 1158673170⟩, ⟨17, 17, 1681092878⟩, ⟨17, 19, 755543892⟩, ⟨17, 21, 2810296252⟩, ⟨17, 34, 1043216880⟩, ⟨17, 36, 2841378314⟩, ⟨17, 41, 67693320⟩, ⟨17, 45, 236910872⟩, ⟨19, 19, 1440532250⟩, ⟨19, 20, 624676136⟩, ⟨19, 47, 169217552⟩, ⟨19, 51, 1158673170⟩, ⟨20, 25, 896154972⟩, ⟨20, 43, 1094716048⟩, ⟨20, 48, 594043454⟩, ⟨21, 21, 1243919006⟩, ⟨21, 41, 1330889868⟩, ⟨21, 50, 1191503266⟩, ⟨22, 22, 3592929738⟩, ⟨22, 25, 6351057202⟩, ⟨22, 33, 236910872⟩, ⟨22, 36, 540077532⟩, ⟨22, 46, 757108706⟩, ⟨22, 49, 1330889868⟩, ⟨23, 38, 559493016⟩, ⟨23, 45, 169217552⟩, ⟨23, 48, 101524232⟩, ⟨25, 25, 3690312510⟩, ⟨25, 46, 3821425502⟩, ⟨26, 36, 74673382⟩, ⟨27, 38, 969046592⟩, ⟨28, 28, 1243919006⟩, ⟨28, 35, 1330889868⟩, ⟨28, 46, 1928628382⟩, ⟨28, 51, 4106630998⟩, ⟨32, 38, 730010158⟩, ⟨34, 36, 186702052⟩, ⟨34, 51, 338435104⟩, ⟨36, 36, 874311792⟩, ⟨36, 42, 2833723470⟩, ⟨36, 46, 170517142⟩, ⟨36, 50, 572073204⟩, ⟨37, 38, 1403548422⟩, ⟨37, 48, 331455042⟩, ⟨38, 48, 813556438⟩, ⟨45, 51, 4106630998⟩, ⟨46, 47, 643039296⟩, ⟨46, 51, 1796224830⟩, ⟨47, 48, 67693320⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 20
  halves := tab [⟨⟨13831, 7⟩, 659555855, leaf8_low0, leaf8_high0⟩, ⟨⟨13831, 3⟩, 611162246, leaf8_low1, leaf8_high1⟩, ⟨⟨6640, 3⟩, 1625971627, leaf8_low2, leaf8_high2⟩, ⟨⟨3448, 7⟩, 563517328, leaf8_low3, leaf8_high3⟩, ⟨⟨12807, 7⟩, 510527236, leaf8_low4, leaf8_high4⟩, ⟨⟨3448, 13⟩, 621959503, leaf8_low5, leaf8_high5⟩, ⟨⟨9735, 3⟩, 1447103409, leaf8_low6, leaf8_high6⟩, ⟨⟨2424, 7⟩, 116465907, leaf8_low7, leaf8_high7⟩, ⟨⟨6640, 13⟩, 240901481, leaf8_low8, leaf8_high8⟩, ⟨⟨4803, 2⟩, 964314191, leaf8_low9, leaf8_high9⟩, ⟨⟨11576, 2⟩, 2542952821, leaf8_low10, leaf8_high10⟩, ⟨⟨9246, 0⟩, 1528990514, leaf8_low11, leaf8_high11⟩, ⟨⟨11576, 6⟩, 351897325, leaf8_low12, leaf8_high12⟩, ⟨⟨7104, 0⟩, 427595139, leaf8_low13, leaf8_high13⟩, ⟨⟨9278, 0⟩, 315201717, leaf8_low14, leaf8_high14⟩, ⟨⟨11326, 0⟩, 235544609, leaf8_low15, leaf8_high15⟩, ⟨⟨11294, 9⟩, 569330292, leaf8_low16, leaf8_high16⟩, ⟨⟨2512, 3⟩, 229384193, leaf8_low17, leaf8_high17⟩, ⟨⟨4803, 8⟩, 1243919006, leaf8_low18, leaf8_high18⟩, ⟨⟨4801, 8⟩, 1830311529, leaf8_low19, leaf8_high19⟩] }

def tree8 : ProofTree 38 := .leaf leaf8_data

theorem checked8 : CheckTree leSystem6 graph tree8 := by decide +kernel

def tree6 : ProofTree 37 := .split normal6 beta6 tree7 tree8

theorem checked6 : CheckTree geSystem5 graph tree6 := ⟨checked7, checked8⟩

def normal9 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta9 : ℤ := 20

def geSystem9 : LinearSystem 38 := leSystem5.append normal9 beta9

def leSystem9 : LinearSystem 38 := leSystem5.append (fun i => -normal9 i) (-beta9)

def leaf10_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf10_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf10_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf10_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf10_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf10_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf10_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf10_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf10_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf10_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf10_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf10_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf10_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf10_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf10_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf10_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low11 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf10_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf10_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low13 : Dual 38 := { den := 3, massCoeff := 1, terms := 7, row := tab [1, 8, 26, 27, 28, 31, 34], coeff := tab [1, 4, 1, 1, 1, 1, 1] }

def leaf10_high13 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low14 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf10_high14 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_low15 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf10_high15 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf10_data : Leaf 38 := {
  den := 443764
  productCount := 66
  products := tab [⟨1, 25, 202472⟩, ⟨1, 42, 14692⟩, ⟨1, 50, 111400⟩, ⟨4, 36, 47798⟩, ⟨5, 20, 39034⟩, ⟨5, 22, 36892⟩, ⟨5, 28, 14692⟩, ⟨5, 45, 10868⟩, ⟨10, 17, 101702⟩, ⟨10, 22, 40550⟩, ⟨10, 27, 53562⟩, ⟨10, 41, 104386⟩, ⟨10, 43, 92230⟩, ⟨11, 27, 8112⟩, ⟨11, 50, 8112⟩, ⟨12, 22, 36394⟩, ⟨12, 36, 6116⟩, ⟨12, 49, 132376⟩, ⟨14, 23, 7798⟩, ⟨14, 38, 35060⟩, ⟨14, 46, 35060⟩, ⟨14, 50, 10086⟩, ⟨14, 51, 10086⟩, ⟨15, 15, 30786⟩, ⟨15, 25, 2800⟩, ⟨15, 32, 14692⟩, ⟨15, 36, 77826⟩, ⟨15, 37, 17220⟩, ⟨15, 38, 49660⟩, ⟨15, 46, 49660⟩, ⟨17, 17, 57504⟩, ⟨17, 19, 33292⟩, ⟨17, 36, 154746⟩, ⟨17, 41, 18600⟩, ⟨19, 20, 12396⟩, ⟨19, 28, 20976⟩, ⟨19, 38, 88788⟩, ⟨19, 46, 49520⟩, ⟨19, 48, 7044⟩, ⟨20, 45, 47798⟩, ⟨20, 47, 53562⟩, ⟨21, 27, 20976⟩, ⟨22, 22, 84398⟩, ⟨22, 33, 22200⟩, ⟨22, 49, 3908⟩, ⟨22, 50, 20976⟩, ⟨25, 25, 57392⟩, ⟨25, 34, 56632⟩, ⟨25, 37, 6042⟩, ⟨25, 42, 33668⟩, ⟨25, 48, 40112⟩, ⟨27, 38, 53562⟩, ⟨27, 48, 10868⟩, ⟨28, 28, 66188⟩, ⟨28, 35, 3908⟩, ⟨28, 41, 17068⟩, ⟨28, 44, 113806⟩, ⟨35, 45, 8112⟩, ⟨36, 51, 5764⟩, ⟨37, 45, 4696⟩, ⟨41, 45, 2756⟩, ⟨42, 48, 7044⟩, ⟨45, 45, 24112⟩, ⟨46, 47, 39268⟩, ⟨48, 48, 15156⟩, ⟨48, 50, 10868⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 7⟩, 6143, leaf10_low0, leaf10_high0⟩, ⟨⟨13831, 3⟩, 28752, leaf10_low1, leaf10_high1⟩, ⟨⟨9735, 3⟩, 25174, leaf10_low2, leaf10_high2⟩, ⟨⟨12807, 7⟩, 45536, leaf10_low3, leaf10_high3⟩, ⟨⟨7136, 4⟩, 19634, leaf10_low4, leaf10_high4⟩, ⟨⟨7136, 0⟩, 13420, leaf10_low5, leaf10_high5⟩, ⟨⟨4803, 2⟩, 23809, leaf10_low6, leaf10_high6⟩, ⟨⟨9246, 0⟩, 60482, leaf10_low7, leaf10_high7⟩, ⟨⟨11294, 9⟩, 1912, leaf10_low8, leaf10_high8⟩, ⟨⟨11326, 8⟩, 3794, leaf10_low9, leaf10_high9⟩, ⟨⟨4801, 8⟩, 39553, leaf10_low10, leaf10_high10⟩, ⟨⟨4803, 8⟩, 33094, leaf10_low11, leaf10_high11⟩, ⟨⟨4577, 9⟩, 11100, leaf10_low12, leaf10_high12⟩, ⟨⟨4833, 8⟩, 996, leaf10_low13, leaf10_high13⟩, ⟨⟨3448, 7⟩, 37269, leaf10_low14, leaf10_high14⟩, ⟨⟨11576, 2⟩, 93096, leaf10_low15, leaf10_high15⟩] }

def tree10 : ProofTree 38 := .leaf leaf10_data

theorem checked10 : CheckTree geSystem9 graph tree10 := by decide +kernel

def leaf11_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf11_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf11_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [12], coeff := tab [1] }

def leaf11_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf11_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [12], coeff := tab [1] }

def leaf11_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_high7 : Dual 38 := { den := 2, massCoeff := 3, terms := 8, row := tab [8, 11, 12, 13, 22, 24, 32, 37], coeff := tab [1, 2, 1, 1, 1, 1, 1, 1] }

def leaf11_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_high8 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf11_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 2, row := tab [19, 34], coeff := tab [1, 1] }

def leaf11_low11 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf11_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf11_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf11_high12 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_low13 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf11_high13 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_low14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high14 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf11_low15 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf11_high15 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_low16 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf11_high16 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_data : Leaf 38 := {
  den := 80840
  productCount := 54
  products := tab [⟨1, 25, 14518⟩, ⟨1, 37, 11994⟩, ⟨1, 50, 9588⟩, ⟨2, 17, 14764⟩, ⟨4, 15, 11850⟩, ⟨4, 25, 8392⟩, ⟨4, 42, 3988⟩, ⟨5, 20, 9512⟩, ⟨10, 18, 12462⟩, ⟨10, 27, 6670⟩, ⟨10, 44, 5712⟩, ⟨11, 38, 19640⟩, ⟨11, 46, 6004⟩, ⟨12, 22, 17798⟩, ⟨12, 41, 6084⟩, ⟨13, 27, 4492⟩, ⟨14, 46, 9674⟩, ⟨15, 15, 9914⟩, ⟨15, 22, 134⟩, ⟨15, 23, 3602⟩, ⟨15, 36, 9314⟩, ⟨15, 38, 5712⟩, ⟨15, 45, 3508⟩, ⟨16, 28, 15036⟩, ⟨17, 17, 9792⟩, ⟨17, 27, 386⟩, ⟨17, 30, 386⟩, ⟨17, 36, 3874⟩, ⟨17, 41, 5524⟩, ⟨17, 47, 5910⟩, ⟨17, 51, 15422⟩, ⟨19, 27, 8392⟩, ⟨20, 25, 560⟩, ⟨20, 51, 19024⟩, ⟨22, 22, 23890⟩, ⟨22, 27, 5678⟩, ⟨22, 44, 3962⟩, ⟨22, 51, 94⟩, ⟨23, 48, 9512⟩, ⟨25, 26, 15596⟩, ⟨25, 31, 560⟩, ⟨25, 34, 6470⟩, ⟨25, 42, 3042⟩, ⟨25, 46, 3962⟩, ⟨25, 48, 3988⟩, ⟨27, 27, 6114⟩, ⟨27, 38, 14532⟩, ⟨27, 41, 8392⟩, ⟨28, 28, 4930⟩, ⟨28, 44, 7420⟩, ⟨38, 47, 9512⟩, ⟨46, 47, 9512⟩, ⟨46, 48, 3962⟩, ⟨46, 51, 3962⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 17
  halves := tab [⟨⟨13831, 7⟩, 7081, leaf11_low0, leaf11_high0⟩, ⟨⟨12807, 7⟩, 2465, leaf11_low1, leaf11_high1⟩, ⟨⟨7152, 3⟩, 47, leaf11_low2, leaf11_high2⟩, ⟨⟨7152, 0⟩, 3057, leaf11_low3, leaf11_high3⟩, ⟨⟨9223, 3⟩, 4709, leaf11_low4, leaf11_high4⟩, ⟨⟨13831, 3⟩, 3906, leaf11_low5, leaf11_high5⟩, ⟨⟨4803, 2⟩, 8763, leaf11_low6, leaf11_high6⟩, ⟨⟨6640, 3⟩, 3042, leaf11_low7, leaf11_high7⟩, ⟨⟨9246, 0⟩, 5709, leaf11_low8, leaf11_high8⟩, ⟨⟨7136, 0⟩, 1652, leaf11_low9, leaf11_high9⟩, ⟨⟨11294, 8⟩, 6603, leaf11_low10, leaf11_high10⟩, ⟨⟨3448, 7⟩, 6231, leaf11_low11, leaf11_high11⟩, ⟨⟨11576, 2⟩, 12729, leaf11_low12, leaf11_high12⟩, ⟨⟨2424, 7⟩, 1635, leaf11_low13, leaf11_high13⟩, ⟨⟨12807, 3⟩, 990, leaf11_low14, leaf11_high14⟩, ⟨⟨4803, 8⟩, 2465, leaf11_low15, leaf11_high15⟩, ⟨⟨4801, 8⟩, 9756, leaf11_low16, leaf11_high16⟩] }

def tree11 : ProofTree 38 := .leaf leaf11_data

theorem checked11 : CheckTree leSystem9 graph tree11 := by decide +kernel

def tree9 : ProofTree 37 := .split normal9 beta9 tree10 tree11

theorem checked9 : CheckTree leSystem5 graph tree9 := ⟨checked10, checked11⟩

def tree5 : ProofTree 36 := .split normal5 beta5 tree6 tree9

theorem checked5 : CheckTree geSystem4 graph tree5 := ⟨checked6, checked9⟩

def leaf12_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf12_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf12_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf12_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf12_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf12_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf12_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf12_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf12_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf12_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf12_data : Leaf 36 := {
  den := 300
  productCount := 36
  products := tab [⟨1, 46, 67⟩, ⟨2, 41, 24⟩, ⟨6, 49, 20⟩, ⟨12, 36, 20⟩, ⟨12, 41, 68⟩, ⟨15, 41, 44⟩, ⟨16, 19, 92⟩, ⟨16, 25, 180⟩, ⟨17, 46, 23⟩, ⟨18, 49, 80⟩, ⟨19, 19, 88⟩, ⟨19, 21, 240⟩, ⟨19, 25, 88⟩, ⟨19, 27, 92⟩, ⟨19, 46, 155⟩, ⟨19, 49, 200⟩, ⟨20, 41, 24⟩, ⟨20, 49, 20⟩, ⟨21, 21, 60⟩, ⟨21, 41, 16⟩, ⟨22, 22, 60⟩, ⟨22, 25, 240⟩, ⟨22, 46, 37⟩, ⟨24, 41, 44⟩, ⟨25, 27, 180⟩, ⟨25, 49, 180⟩, ⟨28, 46, 23⟩, ⟨28, 49, 60⟩, ⟨29, 49, 20⟩, ⟨35, 46, 23⟩, ⟨37, 49, 80⟩, ⟨41, 41, 68⟩, ⟨44, 49, 80⟩, ⟨46, 46, 90⟩, ⟨47, 49, 20⟩, ⟨48, 49, 60⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 5
  halves := tab [⟨⟨12807, 7⟩, 45, leaf12_low0, leaf12_high0⟩, ⟨⟨4743, 13⟩, 75, leaf12_low1, leaf12_high1⟩, ⟨⟨4739, 6⟩, 60, leaf12_low2, leaf12_high2⟩, ⟨⟨4801, 8⟩, 64, leaf12_low3, leaf12_high3⟩, ⟨⟨4545, 9⟩, 56, leaf12_low4, leaf12_high4⟩] }

def tree12 : ProofTree 36 := .leaf leaf12_data

theorem checked12 : CheckTree leSystem4 graph tree12 := by decide +kernel

def tree4 : ProofTree 35 := .split normal4 beta4 tree5 tree12

theorem checked4 : CheckTree geSystem3 graph tree4 := ⟨checked5, checked12⟩

def normal13 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1]

def beta13 : ℤ := 20

def geSystem13 : LinearSystem 36 := leSystem3.append normal13 beta13

def leSystem13 : LinearSystem 36 := leSystem3.append (fun i => -normal13 i) (-beta13)

def normal14 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta14 : ℤ := 20

def geSystem14 : LinearSystem 37 := geSystem13.append normal14 beta14

def leSystem14 : LinearSystem 37 := geSystem13.append (fun i => -normal14 i) (-beta14)

def leaf15_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf15_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf15_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf15_high1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf15_low2 : Dual 37 := { den := 1, massCoeff := 1, terms := 6, row := tab [5, 7, 8, 11, 27, 36], coeff := tab [1, 1, 2, 1, 1, 2] }

def leaf15_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf15_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf15_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf15_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf15_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf15_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf15_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf15_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf15_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf15_low7 : Dual 37 := { den := 2, massCoeff := -2, terms := 8, row := tab [7, 8, 11, 31, 32, 33, 34, 36], coeff := tab [3, 1, 1, 1, 1, 2, 1, 3] }

def leaf15_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf15_data : Leaf 37 := {
  den := 1320
  productCount := 30
  products := tab [⟨1, 50, 210⟩, ⟨2, 41, 264⟩, ⟨9, 46, 72⟩, ⟨12, 36, 900⟩, ⟨12, 41, 88⟩, ⟨13, 41, 264⟩, ⟨15, 41, 88⟩, ⟨16, 19, 88⟩, ⟨16, 25, 792⟩, ⟨18, 46, 72⟩, ⟨19, 19, 704⟩, ⟨19, 21, 1056⟩, ⟨19, 25, 704⟩, ⟨19, 27, 88⟩, ⟨19, 46, 1112⟩, ⟨19, 50, 1002⟩, ⟨21, 21, 264⟩, ⟨22, 22, 264⟩, ⟨22, 25, 1056⟩, ⟨22, 46, 600⟩, ⟨24, 41, 88⟩, ⟨25, 27, 792⟩, ⟨25, 41, 88⟩, ⟨25, 50, 312⟩, ⟨35, 46, 72⟩, ⟨35, 50, 210⟩, ⟨37, 50, 690⟩, ⟨40, 46, 72⟩, ⟨44, 50, 690⟩, ⟨46, 46, 312⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 8
  halves := tab [⟨⟨4743, 13⟩, 288, leaf15_low0, leaf15_high0⟩, ⟨⟨12807, 7⟩, 156, leaf15_low1, leaf15_high1⟩, ⟨⟨12933, 1⟩, 84, leaf15_low2, leaf15_high2⟩, ⟨⟨4801, 1⟩, 27, leaf15_low3, leaf15_high3⟩, ⟨⟨4739, 6⟩, 237, leaf15_low4, leaf15_high4⟩, ⟨⟨4801, 8⟩, 132, leaf15_low5, leaf15_high5⟩, ⟨⟨4545, 9⟩, 308, leaf15_low6, leaf15_high6⟩, ⟨⟨4993, 6⟩, 88, leaf15_low7, leaf15_high7⟩] }

def tree15 : ProofTree 37 := .leaf leaf15_data

theorem checked15 : CheckTree geSystem14 graph tree15 := by decide +kernel

def leaf16_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf16_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf16_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf16_high1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf16_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf16_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf16_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf16_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf16_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf16_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf16_low5 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf16_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 34, 35], coeff := tab [1, 1, 1] }

def leaf16_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf16_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf16_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf16_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf16_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 34, 35], coeff := tab [1, 1, 1] }

def leaf16_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf16_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf16_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf16_low10 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf16_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 34, 35], coeff := tab [1, 1, 1] }

def leaf16_data : Leaf 37 := {
  den := 9325
  productCount := 59
  products := tab [⟨1, 16, 132⟩, ⟨1, 25, 1166⟩, ⟨1, 42, 2496⟩, ⟨1, 48, 1398⟩, ⟨1, 49, 1398⟩, ⟨4, 21, 638⟩, ⟨4, 36, 300⟩, ⟨5, 22, 1098⟩, ⟨10, 17, 1492⟩, ⟨10, 22, 3074⟩, ⟨10, 27, 300⟩, ⟨10, 41, 1322⟩, ⟨10, 48, 3494⟩, ⟨10, 49, 866⟩, ⟨11, 22, 1098⟩, ⟨11, 28, 1696⟩, ⟨11, 38, 300⟩, ⟨11, 41, 816⟩, ⟨11, 46, 300⟩, ⟨11, 49, 404⟩, ⟨12, 22, 298⟩, ⟨12, 41, 628⟩, ⟨12, 50, 2000⟩, ⟨14, 14, 104⟩, ⟨14, 42, 300⟩, ⟨14, 47, 712⟩, ⟨15, 15, 2496⟩, ⟨15, 19, 686⟩, ⟨15, 21, 940⟩, ⟨15, 45, 204⟩, ⟨15, 46, 940⟩, ⟨15, 48, 508⟩, ⟨17, 17, 1470⟩, ⟨17, 19, 2966⟩, ⟨17, 25, 888⟩, ⟨17, 36, 3340⟩, ⟨17, 41, 1868⟩, ⟨19, 20, 2810⟩, ⟨19, 38, 230⟩, ⟨19, 46, 230⟩, ⟨20, 45, 300⟩, ⟨20, 49, 300⟩, ⟨21, 27, 2808⟩, ⟨22, 22, 1258⟩, ⟨22, 39, 3446⟩, ⟨22, 50, 940⟩, ⟨25, 25, 1110⟩, ⟨25, 41, 2012⟩, ⟨25, 42, 1188⟩, ⟨25, 45, 1188⟩, ⟨25, 49, 1188⟩, ⟨26, 28, 298⟩, ⟨27, 38, 300⟩, ⟨28, 28, 536⟩, ⟨28, 40, 1570⟩, ⟨28, 44, 1942⟩, ⟨28, 46, 1166⟩, ⟨28, 47, 2668⟩, ⟨28, 48, 2966⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13831, 7⟩, 896, leaf16_low0, leaf16_high0⟩, ⟨⟨4803, 2⟩, 1352, leaf16_low1, leaf16_high1⟩, ⟨⟨11576, 2⟩, 1047, leaf16_low2, leaf16_high2⟩, ⟨⟨11326, 8⟩, 623, leaf16_low3, leaf16_high3⟩, ⟨⟨13831, 3⟩, 774, leaf16_low4, leaf16_high4⟩, ⟨⟨3448, 7⟩, 1064, leaf16_low5, leaf16_high5⟩, ⟨⟨4803, 8⟩, 268, leaf16_low6, leaf16_high6⟩, ⟨⟨4801, 8⟩, 6, leaf16_low7, leaf16_high7⟩, ⟨⟨9246, 0⟩, 1166, leaf16_low8, leaf16_high8⟩, ⟨⟨2424, 7⟩, 809, leaf16_low9, leaf16_high9⟩, ⟨⟨7136, 0⟩, 1320, leaf16_low10, leaf16_high10⟩] }

def tree16 : ProofTree 37 := .leaf leaf16_data

theorem checked16 : CheckTree leSystem14 graph tree16 := by decide +kernel

def tree14 : ProofTree 36 := .split normal14 beta14 tree15 tree16

theorem checked14 : CheckTree geSystem13 graph tree14 := ⟨checked15, checked16⟩

def normal17 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0]

def beta17 : ℤ := 20

def geSystem17 : LinearSystem 37 := leSystem13.append normal17 beta17

def leSystem17 : LinearSystem 37 := leSystem13.append (fun i => -normal17 i) (-beta17)

def leaf18_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf18_high0 : Dual 37 := { den := 2, massCoeff := 2, terms := 4, row := tab [6, 28, 34, 36], coeff := tab [1, 1, 1, 1] }

def leaf18_low1 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf18_high1 : Dual 37 := { den := 3, massCoeff := 5, terms := 9, row := tab [1, 3, 7, 8, 27, 28, 34, 35, 36], coeff := tab [1, 1, 3, 1, 1, 1, 2, 1, 3] }

def leaf18_low2 : Dual 37 := { den := 3, massCoeff := 0, terms := 6, row := tab [6, 24, 28, 32, 34, 36], coeff := tab [1, 1, 2, 1, 2, 2] }

def leaf18_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf18_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf18_high3 : Dual 37 := { den := 3, massCoeff := 5, terms := 8, row := tab [1, 3, 8, 27, 28, 34, 35, 36], coeff := tab [4, 1, 1, 1, 1, 2, 1, 3] }

def leaf18_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf18_high4 : Dual 37 := { den := 3, massCoeff := 3, terms := 6, row := tab [6, 24, 28, 32, 34, 36], coeff := tab [1, 1, 2, 1, 2, 2] }

def leaf18_low5 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf18_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 5, row := tab [24, 30, 34, 35, 36], coeff := tab [1, 1, 1, 1, 1] }

def leaf18_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf18_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf18_low7 : Dual 37 := { den := 3, massCoeff := 0, terms := 6, row := tab [6, 24, 28, 32, 34, 36], coeff := tab [1, 1, 2, 1, 2, 2] }

def leaf18_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf18_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 5, row := tab [24, 27, 30, 31, 36], coeff := tab [1, 1, 1, 1, 1] }

def leaf18_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf18_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf18_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf18_data : Leaf 37 := {
  den := 42775
  productCount := 73
  products := tab [⟨1, 22, 668⟩, ⟨1, 30, 2304⟩, ⟨1, 36, 26⟩, ⟨1, 48, 2518⟩, ⟨1, 49, 2304⟩, ⟨1, 50, 4608⟩, ⟨2, 38, 1212⟩, ⟨4, 36, 6510⟩, ⟨6, 15, 10480⟩, ⟨9, 49, 5704⟩, ⟨10, 17, 12532⟩, ⟨10, 27, 6510⟩, ⟨10, 28, 26⟩, ⟨10, 48, 22772⟩, ⟨10, 50, 5590⟩, ⟨11, 28, 8150⟩, ⟨12, 20, 3892⟩, ⟨12, 36, 1818⟩, ⟨12, 41, 23080⟩, ⟨12, 48, 5772⟩, ⟨12, 49, 5558⟩, ⟨12, 50, 18706⟩, ⟨13, 14, 3134⟩, ⟨14, 22, 214⟩, ⟨15, 17, 10798⟩, ⟨15, 20, 1128⟩, ⟨15, 21, 6964⟩, ⟨15, 22, 24258⟩, ⟨15, 25, 144⟩, ⟨15, 36, 4582⟩, ⟨15, 42, 428⟩, ⟨15, 48, 214⟩, ⟨17, 17, 9586⟩, ⟨17, 19, 5418⟩, ⟨17, 21, 4634⟩, ⟨17, 41, 5632⟩, ⟨17, 49, 214⟩, ⟨19, 38, 2104⟩, ⟨19, 46, 5220⟩, ⟨20, 20, 4664⟩, ⟨20, 38, 4494⟩, ⟨20, 44, 2976⟩, ⟨21, 22, 7606⟩, ⟨21, 27, 15088⟩, ⟨22, 22, 18188⟩, ⟨22, 25, 20256⟩, ⟨22, 30, 214⟩, ⟨22, 33, 1166⟩, ⟨22, 36, 9944⟩, ⟨22, 38, 12954⟩, ⟨22, 39, 15088⟩, ⟨22, 47, 952⟩, ⟨23, 28, 8150⟩, ⟨23, 50, 6734⟩, ⟨24, 38, 3116⟩, ⟨25, 26, 86⟩, ⟨25, 31, 464⟩, ⟨25, 34, 4162⟩, ⟨25, 42, 5278⟩, ⟨25, 45, 7380⟩, ⟨25, 48, 1468⟩, ⟨26, 49, 1030⟩, ⟨26, 50, 2880⟩, ⟨27, 38, 6510⟩, ⟨28, 48, 7936⟩, ⟨29, 46, 174⟩, ⟨38, 40, 174⟩, ⟨38, 46, 480⟩, ⟨41, 49, 3308⟩, ⟨42, 50, 428⟩, ⟨44, 44, 5846⟩, ⟨44, 46, 3116⟩, ⟨49, 50, 2880⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨3448, 7⟩, 4544, leaf18_low0, leaf18_high0⟩, ⟨⟨3448, 2⟩, 4241, leaf18_low1, leaf18_high1⟩, ⟨⟨13831, 7⟩, 5786, leaf18_low2, leaf18_high2⟩, ⟨⟨5767, 6⟩, 606, leaf18_low3, leaf18_high3⟩, ⟨⟨2544, 3⟩, 2014, leaf18_low4, leaf18_high4⟩, ⟨⟨7136, 0⟩, 5021, leaf18_low5, leaf18_high5⟩, ⟨⟨4801, 8⟩, 2467, leaf18_low6, leaf18_high6⟩, ⟨⟨13831, 3⟩, 6812, leaf18_low7, leaf18_high7⟩, ⟨⟨6624, 0⟩, 3740, leaf18_low8, leaf18_high8⟩, ⟨⟨11326, 8⟩, 7544, leaf18_low9, leaf18_high9⟩] }

def tree18 : ProofTree 37 := .leaf leaf18_data

theorem checked18 : CheckTree geSystem17 graph tree18 := by decide +kernel

def normal19 : IVec := tab [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta19 : ℤ := 20

def geSystem19 : LinearSystem 38 := leSystem17.append normal19 beta19

def leSystem19 : LinearSystem 38 := leSystem17.append (fun i => -normal19 i) (-beta19)

def leaf20_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf20_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf20_low1 : Dual 38 := { den := 3, massCoeff := 2, terms := 9, row := tab [1, 3, 7, 8, 27, 28, 34, 35, 37], coeff := tab [1, 1, 3, 1, 1, 1, 2, 1, 3] }

def leaf20_high1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf20_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf20_low3 : Dual 38 := { den := 3, massCoeff := 2, terms := 9, row := tab [1, 3, 7, 8, 27, 28, 34, 35, 37], coeff := tab [1, 1, 3, 1, 1, 1, 2, 1, 3] }

def leaf20_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_low4 : Dual 38 := { den := 3, massCoeff := 2, terms := 8, row := tab [1, 3, 8, 27, 28, 34, 35, 37], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf20_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf20_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf20_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf20_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf20_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_high8 : Dual 38 := { den := 3, massCoeff := 5, terms := 9, row := tab [1, 3, 7, 8, 27, 28, 34, 35, 37], coeff := tab [1, 1, 3, 1, 1, 1, 2, 1, 3] }

def leaf20_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf20_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf20_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [31, 33, 35], coeff := tab [1, 1, 1] }

def leaf20_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_high12 : Dual 38 := { den := 3, massCoeff := 5, terms := 8, row := tab [1, 3, 8, 27, 28, 34, 35, 37], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf20_low13 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf20_high13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_data : Leaf 38 := {
  den := 1146457190810524207419559910541960307535878449490321667634157943895499451824110671008414929699118195071186400
  productCount := 81
  products := tab [⟨2, 17, 264856175615386623867735612377941500682581047669990025515740753330031314941429639537455194394877375144480000⟩, ⟨5, 46, 192059734121687759833396645279217888657711109494125683082934982946795535632233311881081739823531292469460000⟩, ⟨5, 49, 25576943393229405690714400812875453131158136043271815174945268473996837331520511309663136601575053606472000⟩, ⟨7, 48, 213491410512003583484766934159394186503916087906376636688665730936417899513841928118778728123564364641600000⟩, ⟨9, 51, 50877908629413871744668569664317164860622606156386503210863978186178881082366767189253332989210383348760000⟩, ⟨10, 17, 145773631718076936898102052844835617253640823360920905623497957102439941135597073885818291287761458622566400⟩, ⟨10, 41, 145104930761908544394243735155595774649215017195529651905014991621920772559737520537383738674527633068172000⟩, ⟨10, 45, 131317824743889153995977684482367134563470548124960857107611342067493187534942693315068104931911347224144000⟩, ⟨10, 48, 433190156898140421845512194589381717677072749738524292711190270282596716722452753394161673376474830159252000⟩, ⟨14, 19, 154855182814399148642758926147420734394548805510569650559770785516798104797196830108675562579797203106608000⟩, ⟨14, 27, 1146448874449459243313198436435946781526029392057242539018134975128564120389331153997841770023540638125392⟩, ⟨15, 15, 248507703999160240602571915412416209868358972266743324931676656458503783321386810837682464600478462021400000⟩, ⟨15, 27, 56277293977182431298684355224765971042652214196358329404817284894109038167779229158379329524297226275440000⟩, ⟨15, 45, 49795254142754290366128820976510819803655822079253968866444246394472987047213373355461814253547724686254400⟩, ⟨15, 48, 7120800462419001511262102089664265723764157714641258006323819721295429319188392260856160062258016385872000⟩, ⟨16, 22, 47350203825822471876515079352173021014216483026143934652814085330716665798307794845968433555415320473264000⟩, ⟨16, 25, 7120800462419001511262102089664265723764157714641258006323819721295429319188392260856160062258016385872000⟩, ⟨16, 41, 110206033324914640211682626733495551762181730611644142602544350079114307967999790504465430496254907803776000⟩, ⟨16, 46, 7120800462419001511262102089664265723764157714641258006323819721295429319188392260856160062258016385872000⟩, ⟨16, 51, 213980594168867203228411847771807972879668611871078652957861307952675852515762870928276991977079663868624000⟩, ⟨17, 19, 381719760221642222745451897845939535806192013553367594543720981595112463031768303243375887431910043740288000⟩, ⟨17, 25, 266190217777577146174686123447658405047198470637369582155316351719040072178849616837336725472296290670392000⟩, ⟨17, 27, 56277293977182431298684355224765971042652214196358329404817284894109038167779229158379329524297226275440000⟩, ⟨17, 36, 86971983578924494320311605522726997219216022845721847787582653285615209132983742717077651519027220823305600⟩, ⟨17, 41, 133093490022293544338658669057506465441527550112392524644634060331017213976232697188255193991238625805361600⟩, ⟨19, 19, 74090233382788182390989014599602002887736593364243565446750219481097681249650652809384332076351265729192000⟩, ⟨19, 21, 126128201294111279642010337013478545750811115382323891813160990695589156101946120390567156964823025869296000⟩, ⟨19, 25, 265448112356883554459251202428848754170607556358685694265775932914623732505664910500126066901570735986480000⟩, ⟨19, 26, 162340180904478861018005047530446909787988794264966287083797378475943766773022742992010525063706632621488000⟩, ⟨19, 27, 28141221037713513976738061940263368169795812184969667446549737916709684918841639852668474611036749921968000⟩, ⟨19, 42, 115533607502658683434663408323002388835956450362357775249889571136987081899700038774976302405473087563024000⟩, ⟨19, 46, 94097143799034343253512099472967156272655678745066808060114930956950823951553143292955187154360956898064000⟩, ⟨19, 48, 411850372859218519186779403762827168492943201291720981201678885711124934440381485374008787849562094525184000⟩, ⟨19, 49, 141468851494564682267814550649948561181897857673730249205763450456569611009580927656784962006109982589191000⟩, ⟨19, 51, 177007955053035118343857836300437591012710059509860555615274418450320227176675873470014424615086540242264000⟩, ⟨21, 21, 32031167621405147659507290424287220904103265901482911451030546452951733282123338412046801490762485814912000⟩, ⟨21, 27, 432809229259017754680198833351899217233169597577806261127883809054299422971188418368061302227907272606416000⟩, ⟨21, 49, 7120800462419001511262102089664265723764157714641258006323819721295429319188392260856160062258016385872000⟩, ⟨21, 51, 64062335242810295319014580848574441808206531802965822902061092905903466564246676824093602981524971629824000⟩, ⟨22, 22, 282291431397103029760536298418901468817967036235200424180344792870852471854659429878865561463082870694192000⟩, ⟨22, 25, 728855355257076112527952462961807650312500979436054700185222404086793715660670902288678494601812513614288000⟩, ⟨22, 39, 133093490022293544338658669057506465441527550112392524644634060331017213976232697188255193991238625805361600⟩, ⟨22, 41, 109128501647385764792365123133547235479988153428042961350052597004915622338314994784313390242826567018212000⟩, ⟨22, 44, 67051482335920208037813211305313401213104930040045148497620279508666020802587028502167351228441023560086000⟩, ⟨22, 46, 241357657778833524908041776091778269794953556222577376635396836869171393766174979789019320004955923815872000⟩, ⟨25, 25, 305328253374503870178162963865143316974922040394246412440169109893394797747734801576889997650315560473856000⟩, ⟨25, 27, 35256646191977007482590407907362096144490829660296960372774034229828589068176673876921963235082373812976000⟩, ⟨25, 36, 50877908629413871744668569664317164860622606156386503210863978186178881082366767189253332989210383348760000⟩, ⟨25, 41, 173565965056093431258571874838908277681231541426992894353343143644961898704360891840310706218703363540896000⟩, ⟨25, 48, 47697724345594143852555061248449494625154268911742631638198780540267155083062811756225214800385048837312000⟩, ⟨25, 51, 50877908629413871744668569664317164860622606156386503210863978186178881082366767189253332989210383348760000⟩, ⟨26, 26, 48365811890836561827275559037141504845629364977414919614827569263236298828924908059283949672868120670914975⟩, ⟨26, 36, 324988522913899785498916323959526530348150672054827498997903159415214195767783861507228969789544089215280000⟩, ⟨26, 41, 98811273706443527720659886006421166008993187477415504401355350919699711310814626980083973948031020731472000⟩, ⟨26, 48, 133093490022293544338658669057506465441527550112392524644634060331017213976232697188255193991238625805361600⟩, ⟨26, 49, 180794349402975947461265059549268045324141926391216355874845033183539796350822167142516791191096390056880000⟩, ⟨27, 41, 194622620596194672604893103267640832938105785389027911133052091268509558898984599087166772629990983660544000⟩, ⟨27, 42, 56277293977182431298684355224765971042652214196358329404817284894109038167779229158379329524297226275440000⟩, ⟨27, 46, 34380243063074902336958661300270607058450708412327919278513851618618993229668523649300906598168462042976000⟩, ⟨27, 48, 112554587954364862597368710449531942085304428392716658809634569788218076335558458316758659048594452550880000⟩, ⟨27, 49, 55398871785477225180235092230461857899244373307464068999534039066615178971833451736808461370265050969817600⟩, ⟨27, 51, 381767475191669928023295079333170278248167787555061765493038946717811852089647274281281309417839032495755536⟩, ⟨36, 41, 82910267728265132309433303383148270983179182966733250951436195208798901474540158269170601822151317969168000⟩, ⟨36, 42, 86971983578924494320311605522726997219216022845721847787582653285615209132983742717077651519027220823305600⟩, ⟨36, 48, 173952018628278439158519925691401293734601201035162055309268952438040788124246784058735665716402805581144000⟩, ⟨36, 49, 94097143799034343253512099472967156272655678745066808060114930956950823951553143292955187154360956898064000⟩, ⟨37, 49, 175797198710760453520096145784263471427868691005491736541663632549834585820927011565934115885318389197760000⟩, ⟨37, 51, 566897456681410310159285761063249622653047646403581299646936499842821993305099731778182243896850116865536000⟩, ⟨40, 46, 263310412221115639216242730319638183561872604273309770140344008515300295943078090247471788643618073390588000⟩, ⟨41, 49, 146511038268301500742900758649961250035275321668657193484745683722500207078508773673845593613232030431360000⟩, ⟨42, 42, 133093490022293544338658669057506465441527550112392524644634060331017213976232697188255193991238625805361600⟩, ⟨42, 48, 228492707306265341656859943298937249620483262379890749375572671752158781815718375999569854512223626602048000⟩, ⟨42, 51, 50877908629413871744668569664317164860622606156386503210863978186178881082366767189253332989210383348760000⟩, ⟨44, 51, 205814103687981463035188499107715551241699526203824747537617499041313053870735466636358690831715570378752000⟩, ⟨46, 49, 149361297023345042262635007563838137029799603894781598393207725632946733994384692598310371446728885952956000⟩, ⟨48, 48, 138094978058684863399089811661602680501998994952349669472638985640486132683260343549740031389199213228740400⟩, ⟨48, 49, 59825340626223112803351143115400843764404089681368354006271154186687584557057749250153617392069745759472000⟩, ⟨48, 51, 50877908629413871744668569664317164860622606156386503210863978186178881082366767189253332989210383348760000⟩, ⟨49, 49, 42698282102400716696953386831878837300783217581275327337733146187283579902768385623755745624712872928320000⟩, ⟨49, 51, 7120800462419001511262102089664265723764157714641258006323819721295429319188392260856160062258016385872000⟩, ⟨51, 51, 32031167621405147659507290424287220904103265901482911451030546452951733282123338412046801490762485814912000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 7⟩, 205981358057113244661473005127971525758813791480733884078908411607023340779170609228926653715813447984704000, leaf20_low0, leaf20_high0⟩, ⟨⟨4743, 13⟩, 19576501591452879288165608306270169161597086737370203441078078550754563421802879897508504077242956467456000, leaf20_low1, leaf20_high1⟩, ⟨⟨12807, 7⟩, 25438954314706935872334284832158582430311303078193251605431989093089440541183383594626666494605191674380000, leaf20_low2, leaf20_high2⟩, ⟨⟨4743, 6⟩, 12461400809233252644708678656912465016587276000622201511066684512267001308579686456498280108951528675276000, leaf20_low3, leaf20_high3⟩, ⟨⟨4805, 1⟩, 177863906322681703852975136850096296627984323894209635058462761740013320532577514616865839531476793773248000, leaf20_low4, leaf20_high4⟩, ⟨⟨4801, 8⟩, 257481140655042485793292107855286408309944306084987258763089330479693909005472734586400528677418143316686400, leaf20_low5, leaf20_high5⟩, ⟨⟨7136, 0⟩, 21349141051200358348476693415939418650391608790637663668866573093641789951384192811877872812356436464160000, leaf20_low6, leaf20_high6⟩, ⟨⟨2544, 3⟩, 66548483477277317553800436943511422674334159961106427067015750535167310418378061709637253141208163690656000, leaf20_low7, leaf20_high7⟩, ⟨⟨11576, 6⟩, 3560400231209500755631051044832132861882078857320629003161909860647714659594196130428080031129008192936000, leaf20_low8, leaf20_high8⟩, ⟨⟨11326, 9⟩, 75756533553929024888537341614710139748416039122725277908687333158275162140264173171663553085255989303440000, leaf20_low9, leaf20_high9⟩, ⟨⟨3448, 7⟩, 127224376341648220267923517260348208922464608345504471287548644372122452262656449757865233830542539642344000, leaf20_low10, leaf20_high10⟩, ⟨⟨11326, 0⟩, 56674732493970442819155289936805278747755690285315662239597067979519412731111003375599522529412319681340000, leaf20_low11, leaf20_high11⟩, ⟨⟨11576, 1⟩, 87536736719047380647066875688458990707652490526538223422566956229028294906574546241214519386033891088392000, leaf20_low12, leaf20_high12⟩, ⟨⟨2424, 7⟩, 9003525192011460026019883008659267917743686325056878578676452684255739165361239429302422277671785116168000, leaf20_low13, leaf20_high13⟩] }

def tree20 : ProofTree 38 := .leaf leaf20_data

theorem checked20 : CheckTree geSystem19 graph tree20 := by decide +kernel

def normal21 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1]

def beta21 : ℤ := 20

def geSystem21 : LinearSystem 39 := leSystem19.append normal21 beta21

def leSystem21 : LinearSystem 39 := leSystem19.append (fun i => -normal21 i) (-beta21)

def normal22 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1]

def beta22 : ℤ := 20

def geSystem22 : LinearSystem 40 := geSystem21.append normal22 beta22

def leSystem22 : LinearSystem 40 := geSystem21.append (fun i => -normal22 i) (-beta22)

def normal23 : IVec := tab [0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1]

def beta23 : ℤ := 20

def geSystem23 : LinearSystem 41 := geSystem22.append normal23 beta23

def leSystem23 : LinearSystem 41 := geSystem22.append (fun i => -normal23 i) (-beta23)

def normal24 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta24 : ℤ := 20

def geSystem24 : LinearSystem 42 := geSystem23.append normal24 beta24

def leSystem24 : LinearSystem 42 := geSystem23.append (fun i => -normal24 i) (-beta24)

def leaf25_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf25_high0 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf25_low1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf25_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf25_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf25_high2 : Dual 42 := { den := 3, massCoeff := 5, terms := 8, row := tab [1, 3, 8, 27, 28, 34, 35, 41], coeff := tab [1, 1, 4, 1, 1, 2, 1, 3] }

def leaf25_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf25_high3 : Dual 42 := { den := 3, massCoeff := 3, terms := 5, row := tab [14, 27, 34, 35, 41], coeff := tab [2, 1, 1, 1, 2] }

def leaf25_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf25_high4 : Dual 42 := { den := 6, massCoeff := 7, terms := 9, row := tab [3, 8, 27, 28, 34, 35, 36, 37, 41], coeff := tab [1, 6, 1, 1, 2, 1, 1, 1, 5] }

def leaf25_low5 : Dual 42 := { den := 6, massCoeff := 1, terms := 9, row := tab [3, 8, 27, 28, 34, 35, 36, 37, 41], coeff := tab [1, 6, 1, 1, 2, 1, 1, 1, 5] }

def leaf25_high5 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf25_low6 : Dual 42 := { den := 3, massCoeff := 0, terms := 5, row := tab [14, 27, 34, 35, 41], coeff := tab [2, 1, 1, 1, 2] }

def leaf25_high6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf25_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf25_high7 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf25_low8 : Dual 42 := { den := 6, massCoeff := 0, terms := 9, row := tab [8, 11, 27, 31, 34, 35, 36, 37, 41], coeff := tab [6, 1, 2, 1, 1, 1, 1, 1, 5] }

def leaf25_high8 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf25_data : Leaf 42 := {
  den := 6846481
  productCount := 75
  products := tab [⟨1, 16, 957038⟩, ⟨1, 20, 213028⟩, ⟨1, 23, 85178⟩, ⟨1, 48, 309912⟩, ⟨4, 21, 210468⟩, ⟨4, 36, 519172⟩, ⟨9, 22, 236236⟩, ⟨10, 17, 2695590⟩, ⟨10, 25, 282170⟩, ⟨10, 41, 1983636⟩, ⟨10, 44, 519172⟩, ⟨11, 38, 274580⟩, ⟨11, 50, 1580350⟩, ⟨12, 22, 1778030⟩, ⟨12, 28, 1229650⟩, ⟨12, 41, 362328⟩, ⟨12, 55, 1940948⟩, ⟨13, 48, 982552⟩, ⟨13, 55, 57744⟩, ⟨14, 15, 120350⟩, ⟨14, 52, 473784⟩, ⟨14, 55, 432846⟩, ⟨15, 20, 364582⟩, ⟨15, 25, 153082⟩, ⟨15, 36, 1203394⟩, ⟨15, 42, 464834⟩, ⟨15, 45, 20544⟩, ⟨15, 48, 1575680⟩, ⟨15, 50, 838812⟩, ⟨15, 52, 114692⟩, ⟨16, 52, 519172⟩, ⟨17, 17, 1492109⟩, ⟨17, 27, 434419⟩, ⟨17, 36, 829416⟩, ⟨17, 39, 434419⟩, ⟨17, 41, 94639⟩, ⟨17, 48, 94639⟩, ⟨17, 49, 235533⟩, ⟨18, 48, 259012⟩, ⟨19, 20, 44930⟩, ⟨20, 25, 414708⟩, ⟨20, 45, 784486⟩, ⟨20, 47, 2075896⟩, ⟨21, 22, 338040⟩, ⟨21, 55, 471324⟩, ⟨22, 22, 1931494⟩, ⟨22, 25, 3733804⟩, ⟨22, 39, 210468⟩, ⟨22, 46, 338040⟩, ⟨22, 55, 94806⟩, ⟨25, 25, 1644358⟩, ⟨25, 32, 414708⟩, ⟨25, 41, 2629470⟩, ⟨25, 45, 1229650⟩, ⟨26, 49, 296590⟩, ⟨27, 38, 519172⟩, ⟨27, 55, 519172⟩, ⟨28, 28, 1340058⟩, ⟨28, 44, 519172⟩, ⟨28, 49, 518024⟩, ⟨28, 50, 265314⟩, ⟨28, 52, 276414⟩, ⟨28, 55, 850472⟩, ⟨29, 53, 118118⟩, ⟨33, 48, 129620⟩, ⟨34, 49, 377130⟩, ⟨36, 53, 978994⟩, ⟨41, 48, 377130⟩, ⟨42, 52, 60354⟩, ⟨44, 55, 157580⟩, ⟨46, 49, 274580⟩, ⟨46, 55, 69152⟩, ⟨48, 51, 224734⟩, ⟨50, 55, 505776⟩, ⟨55, 55, 189000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨3448, 7⟩, 1200156, leaf25_low0, leaf25_high0⟩, ⟨⟨13831, 3⟩, 963264, leaf25_low1, leaf25_high1⟩, ⟨⟨11576, 2⟩, 1122867, leaf25_low2, leaf25_high2⟩, ⟨⟨7136, 0⟩, 525425, leaf25_low3, leaf25_high3⟩, ⟨⟨11324, 8⟩, 219306, leaf25_low4, leaf25_high4⟩, ⟨⟨4803, 2⟩, 504752, leaf25_low5, leaf25_high5⟩, ⟨⟨9246, 0⟩, 843339, leaf25_low6, leaf25_high6⟩, ⟨⟨4801, 8⟩, 1111723, leaf25_low7, leaf25_high7⟩, ⟨⟨4803, 8⟩, 355649, leaf25_low8, leaf25_high8⟩] }

def tree25 : ProofTree 42 := .leaf leaf25_data

theorem checked25 : CheckTree geSystem24 graph tree25 := by decide +kernel

def normal26 : IVec := tab [0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta26 : ℤ := 20

def geSystem26 : LinearSystem 43 := leSystem24.append normal26 beta26

def leSystem26 : LinearSystem 43 := leSystem24.append (fun i => -normal26 i) (-beta26)

def leaf27_low0 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf27_high0 : Dual 43 := { den := 3, massCoeff := 3, terms := 5, row := tab [13, 27, 34, 35, 42], coeff := tab [2, 1, 1, 1, 2] }

def leaf27_low1 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 34, 42], coeff := tab [1, 1, 1] }

def leaf27_high1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf27_low2 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf27_high2 : Dual 43 := { den := 2, massCoeff := 2, terms := 6, row := tab [11, 27, 28, 34, 38, 42], coeff := tab [1, 2, 1, 1, 1, 2] }

def leaf27_low3 : Dual 43 := { den := 3, massCoeff := 0, terms := 5, row := tab [13, 27, 34, 35, 42], coeff := tab [2, 1, 1, 1, 2] }

def leaf27_high3 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf27_low4 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 34, 35], coeff := tab [1, 1, 1] }

def leaf27_high4 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 31, 42], coeff := tab [1, 1, 1] }

def leaf27_low5 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf27_high5 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf27_low6 : Dual 43 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 31, 42], coeff := tab [1, 1, 1] }

def leaf27_high6 : Dual 43 := { den := 2, massCoeff := 2, terms := 5, row := tab [11, 28, 34, 38, 39], coeff := tab [1, 1, 2, 1, 1] }

def leaf27_low7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf27_high7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf27_low8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf27_high8 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf27_low9 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf27_high9 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf27_low10 : Dual 43 := { den := 7, massCoeff := 1, terms := 11, row := tab [3, 8, 24, 27, 28, 32, 34, 35, 37, 38, 41], coeff := tab [1, 7, 1, 1, 1, 1, 2, 1, 1, 5, 1] }

def leaf27_high10 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf27_low11 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf27_high11 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf27_low12 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf27_high12 : Dual 43 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 34, 42], coeff := tab [1, 1, 1] }

def leaf27_data : Leaf 43 := {
  den := 10765457364
  productCount := 79
  products := tab [⟨1, 20, 735415252⟩, ⟨1, 25, 1168773602⟩, ⟨1, 42, 1002553530⟩, ⟨1, 48, 1010687726⟩, ⟨1, 56, 2109872796⟩, ⟨4, 21, 1126447668⟩, ⟨5, 22, 10329210⟩, ⟨6, 55, 112997116⟩, ⟨10, 38, 854837284⟩, ⟨10, 45, 1068832348⟩, ⟨11, 38, 954418854⟩, ⟨11, 55, 101638504⟩, ⟨12, 30, 1906249134⟩, ⟨12, 34, 246492462⟩, ⟨12, 41, 266584060⟩, ⟨12, 51, 550192322⟩, ⟨13, 22, 353232044⟩, ⟨14, 23, 123304866⟩, ⟨14, 46, 954418854⟩, ⟨15, 21, 4962359562⟩, ⟨15, 27, 876045042⟩, ⟨15, 28, 4434417022⟩, ⟨15, 30, 740761240⟩, ⟨15, 45, 621803494⟩, ⟨15, 46, 4007940708⟩, ⟨15, 48, 1077723720⟩, ⟨16, 55, 112997116⟩, ⟨16, 56, 248890730⟩, ⟨17, 17, 1868482838⟩, ⟨17, 36, 2628051822⟩, ⟨17, 43, 504181942⟩, ⟨17, 45, 157512854⟩, ⟨17, 56, 676688200⟩, ⟨18, 22, 1291068422⟩, ⟨19, 27, 247407664⟩, ⟨19, 50, 1136616178⟩, ⟨19, 56, 247407664⟩, ⟨20, 43, 873979270⟩, ⟨21, 22, 2294074628⟩, ⟨21, 52, 764639012⟩, ⟨22, 36, 1291068422⟩, ⟨22, 38, 320380004⟩, ⟨22, 45, 205229948⟩, ⟨22, 46, 2614454632⟩, ⟨22, 48, 2567505194⟩, ⟨22, 53, 2791179106⟩, ⟨22, 55, 2086601916⟩, ⟨22, 56, 1931397316⟩, ⟨23, 27, 256522896⟩, ⟨23, 52, 114076044⟩, ⟨25, 25, 1742664126⟩, ⟨25, 32, 167794670⟩, ⟨25, 36, 242297586⟩, ⟨25, 41, 950876570⟩, ⟨25, 51, 207364118⟩, ⟨25, 52, 110109566⟩, ⟨27, 40, 2229421442⟩, ⟨27, 48, 1424471794⟩, ⟨27, 52, 1303842512⟩, ⟨28, 42, 674399066⟩, ⟨28, 48, 2489977932⟩, ⟨28, 49, 218831324⟩, ⟨28, 56, 2785480360⟩, ⟨30, 55, 527942540⟩, ⟨32, 55, 207472712⟩, ⟨34, 56, 128261448⟩, ⟨37, 52, 1165192066⟩, ⟨41, 49, 1303233136⟩, ⟨41, 52, 159136874⟩, ⟨42, 53, 44489804⟩, ⟨42, 55, 1914460396⟩, ⟨42, 56, 933211096⟩, ⟨45, 48, 369797328⟩, ⟨46, 56, 1560365408⟩, ⟨48, 48, 37691572⟩, ⟨48, 49, 82181376⟩, ⟨49, 52, 1428345428⟩, ⟨51, 53, 203744450⟩, ⟨52, 54, 1044617126⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨7136, 0⟩, 713269001, leaf27_low0, leaf27_high0⟩, ⟨⟨13831, 7⟩, 1517123346, leaf27_low1, leaf27_high1⟩, ⟨⟨7136, 3⟩, 111873140, leaf27_low2, leaf27_high2⟩, ⟨⟨9246, 0⟩, 1651500834, leaf27_low3, leaf27_high3⟩, ⟨⟨9742, 0⟩, 124445365, leaf27_low4, leaf27_high4⟩, ⟨⟨12807, 7⟩, 1126995518, leaf27_low5, leaf27_high5⟩, ⟨⟨6640, 3⟩, 675561588, leaf27_low6, leaf27_high6⟩, ⟨⟨9790, 11⟩, 114116212, leaf27_low7, leaf27_high7⟩, ⟨⟨11326, 8⟩, 1430043372, leaf27_low8, leaf27_high8⟩, ⟨⟨4801, 8⟩, 1542851782, leaf27_low9, leaf27_high9⟩, ⟨⟨5825, 8⟩, 53390374, leaf27_low10, leaf27_high10⟩, ⟨⟨3448, 7⟩, 792290315, leaf27_low11, leaf27_high11⟩, ⟨⟨2528, 3⟩, 911996517, leaf27_low12, leaf27_high12⟩] }

def tree27 : ProofTree 43 := .leaf leaf27_data

theorem checked27 : CheckTree geSystem26 graph tree27 := by decide +kernel

def normal28 : IVec := tab [0, 0, 0, 10622, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta28 : ℤ := 56741

def geSystem28 : LinearSystem 44 := leSystem26.append normal28 beta28

def leSystem28 : LinearSystem 44 := leSystem26.append (fun i => -normal28 i) (-beta28)

def leaf29_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf29_high0 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf29_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf29_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 2, row := tab [21, 39], coeff := tab [1, 1] }

def leaf29_low2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf29_high2 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf29_low3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf29_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf29_low4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf29_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 32, 38], coeff := tab [1, 1, 1] }

def leaf29_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf29_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf29_low6 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf29_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf29_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf29_high7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf29_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf29_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf29_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_high9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_data : Leaf 44 := {
  den := 23320417505167910352794432125
  productCount := 73
  products := tab [⟨1, 57, 658750087395485196672840⟩, ⟨2, 17, 4844824919594502655071494400⟩, ⟨2, 53, 1296895267003660594832270728⟩, ⟨5, 15, 3449321496430826895864370778⟩, ⟨5, 17, 682356638266762637585993766⟩, ⟨10, 19, 1841538443948082436873233766⟩, ⟨10, 27, 2566435877935186210882832032⟩, ⟨10, 28, 1331889443438626700445795872⟩, ⟨10, 43, 4789201945199748801200050102⟩, ⟨10, 57, 211682822067441751600624⟩, ⟨11, 28, 2244592022888525481747266700⟩, ⟨12, 22, 4314346869442475410221786954⟩, ⟨12, 27, 317940941934819925381003904⟩, ⟨12, 41, 3806989034295906384170094782⟩, ⟨15, 15, 14293706397085182971717856308⟩, ⟨15, 22, 30990123582788105547770654914⟩, ⟨15, 28, 1506250778222846855090324182⟩, ⟨15, 30, 1275995311787293947299834732⟩, ⟨15, 35, 1046610707813087291529428480⟩, ⟨15, 48, 1186655892796873992996946748⟩, ⟨15, 52, 952986684842726853638199460⟩, ⟨15, 57, 29932304832877040612032⟩, ⟨17, 17, 2926948661155288119333260466⟩, ⟨17, 19, 2322606019600381238829263212⟩, ⟨17, 22, 1584264774934702612172320694⟩, ⟨17, 36, 6755805458978516213252847860⟩, ⟨17, 51, 964108672432314174278091802⟩, ⟨17, 57, 29932304832877040612032⟩, ⟨19, 20, 3149503602226673135096803382⟩, ⟨19, 46, 738341244665678626656942518⟩, ⟨19, 48, 2203550014975744798046466388⟩, ⟨19, 50, 6863244825204072012905961216⟩, ⟨19, 52, 662783081733920412841182858⟩, ⟨20, 43, 537654067121615320642892214⟩, ⟨21, 27, 738341244665678626656942518⟩, ⟨21, 47, 870862461346252020083198⟩, ⟨21, 56, 7516176093957134607920838138⟩, ⟨22, 22, 17743027893516009867582227086⟩, ⟨22, 25, 2996430275531079943179560838⟩, ⟨22, 26, 1046610707813087291529428480⟩, ⟨22, 28, 1506250778222846855090324182⟩, ⟨22, 30, 1275995311787293947299834732⟩, ⟨22, 48, 4446560496015951788190629258⟩, ⟨22, 52, 7092219130329892115871319384⟩, ⟨22, 57, 807047475104277269813480⟩, ⟨24, 52, 3736521656869425657898177626⟩, ⟨25, 26, 1063621083583782066918176252⟩, ⟨25, 27, 100860555251135831060090616⟩, ⟨25, 28, 1128636901643505010152547022⟩, ⟨25, 32, 381345258709828458462960060⟩, ⟨25, 35, 682275824873953608455216192⟩, ⟨25, 36, 894650053077465488836874672⟩, ⟨25, 37, 300930566164125149992256132⟩, ⟨25, 48, 1966907327411063656526607880⟩, ⟨25, 56, 3382858599039360692141675432⟩, ⟨25, 57, 357904358522436118300016⟩, ⟨26, 28, 168258365360155584679723706⟩, ⟨28, 41, 2076333657528369897067542994⟩, ⟨28, 48, 3256321514208040308319181554⟩, ⟨28, 57, 29932304832877040612032⟩, ⟨29, 53, 144702571145147316943101552⟩, ⟨30, 48, 355019419573263065146225816⟩, ⟨36, 53, 189416893211749100670688268⟩, ⟨38, 45, 738341244665678626656942518⟩, ⟨38, 47, 8253646476161466982557697458⟩, ⟨38, 49, 4280957969654437823715091710⟩, ⟨40, 52, 1653247556362473657038107438⟩, ⟨42, 55, 4162976262180124511533377214⟩, ⟨46, 49, 4280957969654437823715091710⟩, ⟨47, 49, 2463940086600725942166600732⟩, ⟨47, 52, 3694146779171094977137766420⟩, ⟨48, 55, 2039021785764553962172011168⟩, ⟨51, 52, 1275995311787293947299834732⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨11326, 8⟩, 6623547844636047840094213914, leaf29_low0, leaf29_high0⟩, ⟨⟨11806, 8⟩, 996616583273814524921671062, leaf29_low1, leaf29_high1⟩, ⟨⟨4801, 8⟩, 1724660748215413447932185389, leaf29_low2, leaf29_high2⟩, ⟨⟨11806, 12⟩, 72351285572573658471550776, leaf29_low3, leaf29_high3⟩, ⟨⟨11806, 7⟩, 92335140953802436021409768, leaf29_low4, leaf29_high4⟩, ⟨⟨13831, 7⟩, 3766141732170588138908528259, leaf29_low5, leaf29_high5⟩, ⟨⟨6624, 0⟩, 2585770342021906800540263583, leaf29_low6, leaf29_high6⟩, ⟨⟨12807, 7⟩, 1868260828434712828949088813, leaf29_low7, leaf29_high7⟩, ⟨⟨13831, 3⟩, 1463474330577644059666630233, leaf29_low8, leaf29_high8⟩, ⟨⟨2424, 7⟩, 4127258669311406617288890328, leaf29_low9, leaf29_high9⟩] }

def tree29 : ProofTree 44 := .leaf leaf29_data

theorem checked29 : CheckTree geSystem28 graph tree29 := by decide +kernel

def normal30 : IVec := tab [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0]

def beta30 : ℤ := 20

def geSystem30 : LinearSystem 45 := leSystem28.append normal30 beta30

def leSystem30 : LinearSystem 45 := leSystem28.append (fun i => -normal30 i) (-beta30)

def leaf31_low0 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf31_high0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_low1 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf31_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf31_low2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf31_high2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf31_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf31_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf31_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf31_high4 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_low5 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf31_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf31_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf31_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf31_low7 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf31_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf31_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf31_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf31_data : Leaf 45 := {
  den := 2074896314529989464516152676918522898927193040967193215461569037164697404777540959383328744242839205517224094126796652630059537288
  productCount := 91
  products := tab [⟨5, 52, 262026815517841745907210541430201310520158780302390648854133331677027057731618376494872642930190321932884937078413263319133897600⟩, ⟨8, 58, 47767177210681004908900218494620603637738833364143358037721880240135298996883283089980463733768675719938334857058573149159828480⟩, ⟨9, 49, 390828593401135691485196705399372348963639373098563836318401122925724161059395813069197927094297017986114907662294422440268753600⟩, ⟨10, 17, 948597767787704590650108793910999495742365427228560024799670392631112432689670369433064767486357269433376854891512746501739956800⟩, ⟨10, 39, 259360845011119518841294155107510308814285071781872139345443021616359631272139701152628299179447106448102677544185221395828756200⟩, ⟨10, 48, 108894766132328195144713574343011420438338129428984614533689552338216242349721066015855285896618926962607649011459326997397605440⟩, ⟨10, 52, 294248800179455721062907237494234844619334888528338777484715336307194242777985396093909895210884725563645164930212221979834918400⟩, ⟨10, 58, 140092719203086455432523850204056663155161279648602469427465573719785494263783488213828424374299896913573709038465010097016992400⟩, ⟨11, 49, 268420020710084883664987482646841199290333838842817220538621497145003499376082485022125018555702050657803547264357279581711520000⟩, ⟨14, 22, 242491846961615810298770958027347036696282790690368260363625589316108598343870452297172800045824530418957787947815450898539081000⟩, ⟨15, 19, 48757130132638656283480885555458857009473956052989018362589810852161601701289969929475816033734181891027135204128814466056580800⟩, ⟨15, 22, 856452687744814283425755841723317963883887762691336049651542748689826102809711031400241225112518609206049434627092817744948777600⟩, ⟨15, 38, 67870127666461182500525573299161576138317588877499251417499108460355791360933753572650396046958121313522195992870899056852384800⟩, ⟨15, 57, 33394285149072008224108061549556495840664369836900812075833454719839851955858806095000431711775478335299584950780878739203975⟩, ⟨15, 58, 184482609422135222606778269323333692462043774907607797860775371024188859063865059397266991048142293289445419173688232792012086000⟩, ⟨16, 22, 62294521665488290899525616931134115742922973361003931852023266161897001506472353163679776246333716098389557654954418071977345600⟩, ⟨17, 17, 185524304345055688708674955760356808771574933155378220950080517004096920211109179858406265394547981590831925560897136784683262400⟩, ⟨17, 19, 256422668600076970224142522042440676067676281061377192349768589857574918662465615969642808663511042420369279549348931555093312000⟩, ⟨17, 21, 355632536166666511639377053901360086954603295061578622193961829850402691039821419877000317697159859945663398020628316193649524800⟩, ⟨17, 25, 341991385582501315296259227639249774034514587113383162634393210412727473597032450163063646757220707195890163756754784393293797120⟩, ⟨17, 27, 123954273979340237576099024778654277459294683656790840622237703837429018582009623408009368958489006718054266670467742173590886080⟩, ⟨17, 36, 433452371114473716419697081138578872264969572019019191782795186810902397468507445761926746573870506666692146032747904250563126800⟩, ⟨17, 51, 36343557899647321111518926193409087859326570568160427169425136787005808203739321180623073770368384343046235069885827201963265200⟩, ⟨17, 58, 12590332282093180526276415296481082952149760766110298026477816583318428702531053454011082484439179924665178521562389388147027000⟩, ⟨19, 25, 438506995688903104020332385954965882943739708992031245903635624176113191016813515350835474901333252139060197085014188751710474400⟩, ⟨19, 27, 119367427822376495981103232130698483921295329144956382236819800134771268538108288855355156305938431394050640088017563823460950400⟩, ⟨19, 38, 67098328062578183978842268983037492827576237475907220129169338925625377244533654029535679389707709130852433991530505037726842400⟩, ⟨19, 50, 323936402340418664348718414134278181621107069245930100570226794345330804772549994092670447138411488053548650320492562233157548560⟩, ⟨19, 52, 67227553346033925355033536522712539545381697545816637002647970256965088518257124304657703469193948063131180040908098623955612800⟩, ⟨20, 20, 98306126738085624076942139435911165437672567530225730235772758193297602175730370598173629527693661315006660036908914561322189850⟩, ⟨20, 38, 15445807147064189707670123381092425338815984423734320953574770518095858934320974758469179107460869862914303377321204251860769600⟩, ⟨20, 52, 59188528813948035995477588487292368414036529851964481879150229972671611573990676649728169701807263595129612624980462568937148800⟩, ⟨20, 58, 143488326987490930292000279005691762505378349262418834500662220521015646719164005906613241258442746048127057609516302506583636800⟩, ⟨21, 21, 140092719203086455432523850204056663155161279648602469427465573719785494263783488213828424374299896913573709038465010097016992400⟩, ⟨21, 36, 15445807147064189707670123381092425338815984423734320953574770518095858934320974758469179107460869862914303377321204251860769600⟩, ⟨21, 41, 296412394298422307247193320122868924359182939179282444966220596132982435739588229888718056205082407369260202907640253023804292800⟩, ⟨21, 48, 269668418873000745691055576953888269529782974742053953691072873173615599432256961026578081209135122493838229712965944480303153600⟩, ⟨21, 49, 186827727338518297470423755797782849569612127978467219020022515571106514051965038965876317205533932610921420264879184903774951500⟩, ⟨21, 56, 211575938456347788255238800922001457016519919506880632791647609754249339994885689005156804892619655781534513315302892077246169600⟩, ⟨21, 57, 64304015856411149476890645201149595143126635352803326906460306316865198129387637569695615248374446761728286469038555787666400⟩, ⟨22, 22, 1135926301687191858852378042135363745236036569260527133050002726663067929940918743149612628915966000672574535720176626347400846400⟩, ⟨22, 25, 1706563666582040857701296452541724635511745561073620230485991952883975798666386672672915199334586877930711109048129977468411697600⟩, ⟨22, 36, 418637571219712211227844148927668238262528495136340476297385428496527563596926706160361444320518813495063197270878902010466702400⟩, ⟨22, 39, 333105611387588705049553808493978423699584695673429594826642488110759758539073039778230542853293769209942317000655680864275230400⟩, ⟨22, 41, 241503213059534240494844393608304680994285116019841598603625633242774214037008770909332580219550748299216919418192140578411038560⟩, ⟨22, 48, 276651568011860820097380432114677662735237409900663615301805889724116940023615681229470185791410246877976189380464236155550673280⟩, ⟨22, 52, 88223531531341442629479586619247601108481221267534459997819988455328630479971929840894035626394606287858548581959067435431513920⟩, ⟨23, 49, 169378511027669889855539040070210813919533108102447111409268912075989963279764702793553174974332804211005830232937287442173881600⟩, ⟨25, 25, 438506995688903104020332385954965882943739708992031245903635624176113191016813515350835474901333252139060197085014188751710474400⟩, ⟨25, 27, 119367427822376495981103232130698483921295329144956382236819800134771268538108288855355156305938431394050640088017563823460950400⟩, ⟨25, 36, 160923560600958645353674261254824878076190077541227598009713821992988814122647735368627459556884673307733674515864097763748535200⟩, ⟨25, 41, 437055408748379471489346936728399564907459751797465320590800835557644025770207183701280260940827262983121992995195943112189174400⟩, ⟨25, 42, 85562340622224995906406319210725050330485796876493901639733780327046476295963612751382531688065024807621501870246670975943507200⟩, ⟨25, 48, 25936084501111951884129415510751030881428507178187213934544302161635963127213970115262829917944710644810267754418522139582875620⟩, ⟨26, 49, 85562340622224995906406319210725050330485796876493901639733780327046476295963612751382531688065024807621501870246670975943507200⟩, ⟨28, 41, 227086556951265065971987686031163448796915265248295846143536318776542765611588583917743518322034647924575657699856325779856062400⟩, ⟨28, 49, 86541563747352189399740063962628058281877419678997010890442839359273610434650887058048913663131893097637516006605038268394539200⟩, ⟨30, 48, 17583786102448780938392824075085444665375259103855738260708001465515907204890827196788359266403193657498486613165099755649407200⟩, ⟨36, 36, 244951909177168434461222257601537513880158123349545909381807298193228540645909717755260060336144489423208084347286042429393825300⟩, ⟨36, 53, 411909937588937440694093357214039603438949047476172859108285432429783405948572450405018967229026872331516818401747173156627718400⟩, ⟨36, 55, 18838141790690911874335243431933303882749629078838962131445926343081892803164491912512561289298363114259079043416825419152283200⟩, ⟨37, 58, 381365479268686644526762745204812665920070261311662460345947371348665875266199186741559368263859919761696148912322194700408638400⟩, ⟨38, 42, 228798323815214624188644357370517202154007155215143422384736762852918334181692968800588856357220366336920848514654206117833800064⟩, ⟨38, 52, 485238067703343184456516472201140979876884663397195706203961124039919394803325917077086595713505274285974109945099969764894434880⟩, ⟨39, 44, 111388657646880803881313700298804427364450851881056666160990266125762873220034734810812995858120441506132518355818495083682244768⟩, ⟨39, 48, 7980333692649831348962897080231086425054925285596065826013631434349527116065836958542409205521449429172390078282622196794730960⟩, ⟨40, 41, 34014537050638625421809069522296433942857058594343887127271215949686509019297009987229940875993063140734777382843963461748033600⟩, ⟨40, 48, 487854361588404784351694085659409811644867130666627420307248412213065431246288900861837845771499927368274412332748979577640156800⟩, ⟨40, 52, 561572612241467479925932561928435364302234633684227501713176629412813462493589439886995186918976778309370145291322783717924872120⟩, ⟨40, 58, 148057246197302398695331738795041060710064241982013442360011694751851528203593316838887310486357745188464644065424327389779631680⟩, ⟨41, 41, 94851966175495138319101862439318055794938540537370382389190590762554379436668233564389777985626370358163264930444880967617373696⟩, ⟨41, 48, 165129396131647029296879323667065386926742052622368420898136733485848346553888252636967498439509576423705510962387822618797547200⟩, ⟨41, 51, 78764681782118725895403864891651720681127787525948155115752761445315289323426373451991240531719294799857646108863190879427388000⟩, ⟨41, 53, 627475284499582673283130967375730149914102638720056611580334832474648968160297320196447625969081690822347519751116469552297270400⟩, ⟨41, 57, 22907513392948494533445977521671145552254349118923178973999517738900162104667801049187539647759412884704669778466283602196000⟩, ⟨42, 42, 134503817604066232937886873211971339746409261455423596174894999520492561169823777005826365568087341069791824273711358173394721600⟩, ⟨42, 48, 79308688143896051215932923462627119224202873189498092196540428097564515347679082170638405534211098665948752637478125550790611400⟩, ⟨42, 57, 11669579549928472752410000449882722411908744460251444231052316309304181753154737658445619370974299257960296240864972902804640⟩, ⟨44, 52, 108737381010009466722767175189458867438716308169512169650709801576056658244576216953829190672024883131183154649540755922101467840⟩, ⟨44, 58, 145606088427295168472305490586672454071177584158244008053582047223219442117692463804984308311268550988408520726560124292395091200⟩, ⟨46, 46, 261056013932760822886008495990565931747711771597439931105870753783786818404637346258201033161012120215737335567349830685997571600⟩, ⟨46, 49, 291569054522304295690866631885567144549392368277660182793569932797476186789594958158510244829182368033161179984312797909036248800⟩, ⟨47, 52, 930513908855683186018327275780453651798619248761278113967422770535886747283378401503727845301700583660298202768173294306087379700⟩, ⟨47, 58, 16048847868091373541560743299470251153149131513574408622480452166316176078718036756405729009998936973584254080082179445487746240⟩, ⟨48, 53, 145199986253689629209324922534833357470066287650703266651809886341004580590487946284230041731292903407051397570375499199287498400⟩, ⟨48, 58, 457524187266806342225653734290776612178008497412965459294770274087286091120516102033288123271608940588226071622888536619608030600⟩, ⟨49, 52, 139518247661153948066351338609557269569063693786110530130652108179834836132599287516586257489633615882427647230665153578445813680⟩, ⟨49, 57, 11669579549928472752410000449882722411908744460251444231052316309304181753154737658445619370974299257960296240864972902804640⟩, ⟨51, 58, 140092719203086455432523850204056663155161279648602469427465573719785494263783488213828424374299896913573709038465010097016992400⟩, ⟨52, 57, 10918316850907361723766426278113584617893587130868872905290420548317252060049998670801784649186142929803343624086064033973500⟩, ⟨57, 58, 24090794916852790671442700715550254840270297126903217288150188491751090375480305050431537373181971237684686761214562252672800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 7⟩, 239222238222020826790087785416809508365175877972926773231561563467324648138067677298424219478454742888602940228989663028623229248, leaf31_low0, leaf31_high0⟩, ⟨⟨7136, 0⟩, 270228739988935399019241928311335769093026348855404720495818323767894519558741251484052135045403553717162472639468180842766088000, leaf31_low1, leaf31_high1⟩, ⟨⟨4743, 13⟩, 33549164031289091989421134491518746413788118737953610064584669462812688622266827014767839694853854565426216995765252518863421200, leaf31_low2, leaf31_high2⟩, ⟨⟨5767, 6⟩, 179349377176094570405902366572108469880519036224722313943793684098347047556293325387212415527963423832965189836813625525580540800, leaf31_low3, leaf31_high3⟩, ⟨⟨4801, 8⟩, 321020215711876234641299935378352382230511334130015327189831362604399845499101215011555026908900569490481804658463217425780498240, leaf31_low4, leaf31_high4⟩, ⟨⟨13831, 3⟩, 209161971783160902291366254118959926463133122404735596246325017432548089735596533187603467080199279393631191567891307577281255000, leaf31_low5, leaf31_high5⟩, ⟨⟨3448, 7⟩, 335977287191647166639050634187409415356798167384832180508757699774365211626054054884805149046461021919642855812161162070745347200, leaf31_low6, leaf31_high6⟩, ⟨⟨3448, 13⟩, 167026031707841141385323220069235663726206259378802012639695732741601213789767970810309380877467070819186304813035380672143688800, leaf31_low7, leaf31_high7⟩, ⟨⟨11326, 8⟩, 190635401392993308123028460212178016598515791775756885377742407366485374783250486066911879024041015658259225039134809867506622400, leaf31_low8, leaf31_high8⟩, ⟨⟨11326, 0⟩, 128725887324130823231430958160615000799518984102043795763458576448918765468401618237687231559094673231865892535074053100768846400, leaf31_low9, leaf31_high9⟩] }

def tree31 : ProofTree 45 := .leaf leaf31_data

theorem checked31 : CheckTree geSystem30 graph tree31 := by decide +kernel

def leaf32_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf32_high0 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf32_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf32_high1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf32_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf32_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf32_low3 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf32_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf32_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf32_high4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf32_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf32_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf32_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf32_high6 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 33, 35], coeff := tab [1, 1, 1] }

def leaf32_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 33, 35], coeff := tab [1, 1, 1] }

def leaf32_high7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf32_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [44], coeff := tab [1] }

def leaf32_high8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf32_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [31, 35, 38], coeff := tab [1, 1, 1] }

def leaf32_low10 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf32_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf32_low11 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_high11 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf32_low12 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 34, 44], coeff := tab [1, 1, 1] }

def leaf32_high12 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [41], coeff := tab [1] }

def leaf32_low13 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [44], coeff := tab [1] }

def leaf32_high13 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 38, 41], coeff := tab [1, 1, 1] }

def leaf32_low14 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf32_high14 : Dual 45 := { den := 1, massCoeff := 1, terms := 3, row := tab [34, 38, 44], coeff := tab [1, 1, 1] }

def leaf32_low15 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 34, 38], coeff := tab [1, 1, 1] }

def leaf32_high15 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [44], coeff := tab [1] }

def leaf32_low16 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [44], coeff := tab [1] }

def leaf32_high16 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf32_low17 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 38, 41], coeff := tab [1, 1, 1] }

def leaf32_high17 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [44], coeff := tab [1] }

def leaf32_low18 : Dual 45 := { den := 1, massCoeff := -1, terms := 2, row := tab [20, 33], coeff := tab [1, 1] }

def leaf32_high18 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf32_low19 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf32_high19 : Dual 45 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 38], coeff := tab [1, 1] }

def leaf32_data : Leaf 45 := {
  den := 38746318235816203966918
  productCount := 71
  products := tab [⟨5, 48, 2955635669236158394956⟩, ⟨9, 14, 592765751683960421284⟩, ⟨10, 17, 3281206621936386841366⟩, ⟨10, 41, 13060309217497043259102⟩, ⟨12, 28, 348964178474790149776⟩, ⟨12, 48, 4250239554393143472202⟩, ⟨13, 49, 115121216331403757044⟩, ⟨14, 44, 2871413959511057200136⟩, ⟨14, 52, 1127360223273579727002⟩, ⟨15, 20, 7516267813808394971490⟩, ⟨15, 45, 2509179519569471514462⟩, ⟨15, 46, 1891729726495954541310⟩, ⟨15, 48, 3974856638897658163296⟩, ⟨16, 22, 5422086180004296117428⟩, ⟨17, 17, 8347960356479206229520⟩, ⟨17, 19, 6034629387713076444288⟩, ⟨17, 21, 2241873944068364565532⟩, ⟨17, 36, 14152283180677100178734⟩, ⟨17, 44, 29402478554591741378⟩, ⟨17, 49, 2796351490686696600880⟩, ⟨19, 20, 12745723138957405620614⟩, ⟨19, 25, 4025082630888547659576⟩, ⟨19, 38, 4559030234855974712352⟩, ⟨20, 45, 775771584009474053786⟩, ⟨20, 55, 658942493997284375982⟩, ⟨21, 21, 1553104828019524861544⟩, ⟨21, 25, 2843259923223993328488⟩, ⟨21, 27, 620383964559512040096⟩, ⟨21, 41, 1806007025357683943992⟩, ⟨21, 52, 5336787622362989106738⟩, ⟨21, 57, 1085920296213214016⟩, ⟨22, 22, 7463935650660832985270⟩, ⟨22, 25, 8393687095000898064262⟩, ⟨22, 26, 1756002029566209242864⟩, ⟨22, 39, 6732943170931975200620⟩, ⟨22, 41, 50004995791474701128⟩, ⟨22, 48, 9221844472467543086268⟩, ⟨22, 58, 620383964559512040096⟩, ⟨25, 25, 6368709791367598258314⟩, ⟨25, 34, 5152903785109808453904⟩, ⟨25, 38, 281056233625222954096⟩, ⟨25, 41, 1866353445116080438316⟩, ⟨25, 42, 7486865335253803230112⟩, ⟨25, 45, 2343627160479050598738⟩, ⟨26, 38, 1434714078006758429768⟩, ⟨26, 52, 749473962901518305116⟩, ⟨28, 28, 5625980640580339755750⟩, ⟨28, 41, 1806007025357683943992⟩, ⟨28, 44, 5518039097891916432214⟩, ⟨28, 47, 8658649784452260700318⟩, ⟨28, 58, 620383964559512040096⟩, ⟨30, 52, 377886260372061421886⟩, ⟨34, 36, 1304741706921101289296⟩, ⟨36, 36, 4081033513366105942402⟩, ⟨36, 56, 493007476703465178930⟩, ⟨36, 57, 337791944705577176⟩, ⟨37, 55, 2860391636654318421522⟩, ⟨38, 42, 2212471465513772824154⟩, ⟨38, 58, 658942493997284375982⟩, ⟨39, 48, 462389940542701824672⟩, ⟨40, 48, 6655013352272588484384⟩, ⟨40, 52, 9179757100815278257656⟩, ⟨41, 49, 13301098221597542857480⟩, ⟨41, 53, 2561038067252000935688⟩, ⟨42, 52, 6444933057939962731422⟩, ⟨42, 55, 2701478197529759553484⟩, ⟨46, 47, 6771501700369747536506⟩, ⟨48, 57, 43531344430681776⟩, ⟨48, 58, 24121687468617086018⟩, ⟨52, 53, 1434048583403324134724⟩, ⟨53, 58, 3345983849557888679598⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 20
  halves := tab [⟨⟨13831, 3⟩, 4173980178239603114760, leaf32_low0, leaf32_high0⟩, ⟨⟨13831, 7⟩, 752218362885155019752, leaf32_low1, leaf32_high1⟩, ⟨⟨3448, 7⟩, 491856225349910625726, leaf32_low2, leaf32_high2⟩, ⟨⟨2424, 7⟩, 4809106036108462602526, leaf32_low3, leaf32_high3⟩, ⟨⟨12807, 7⟩, 3256178781970678366932, leaf32_low4, leaf32_high4⟩, ⟨⟨3448, 13⟩, 776552414009762430772, leaf32_low5, leaf32_high5⟩, ⟨⟨7136, 0⟩, 5830948040193229598010, leaf32_low6, leaf32_high6⟩, ⟨⟨9246, 0⟩, 1965591932593138355477, leaf32_low7, leaf32_high7⟩, ⟨⟨4803, 2⟩, 1721455826810579336487, leaf32_low8, leaf32_high8⟩, ⟨⟨11806, 0⟩, 2018987459126364013368, leaf32_low9, leaf32_high9⟩, ⟨⟨11326, 8⟩, 895699134589366199047, leaf32_low10, leaf32_high10⟩, ⟨⟨11576, 6⟩, 2040516756683052971201, leaf32_low11, leaf32_high11⟩, ⟨⟨5827, 8⟩, 625401905596900654752, leaf32_low12, leaf32_high12⟩, ⟨⟨4803, 8⟩, 2294737891556645274403, leaf32_low13, leaf32_high13⟩, ⟨⟨11576, 2⟩, 3708849884022095502749, leaf32_low14, leaf32_high14⟩, ⟨⟨11294, 8⟩, 661943565707342100501, leaf32_low15, leaf32_high15⟩, ⟨⟨4833, 8⟩, 1271321612354866221091, leaf32_low16, leaf32_high16⟩, ⟨⟨11324, 8⟩, 359210954866630359444, leaf32_low17, leaf32_high17⟩, ⟨⟨6337, 8⟩, 556468689700496229289, leaf32_low18, leaf32_high18⟩, ⟨⟨9790, 8⟩, 535292583451924990631, leaf32_low19, leaf32_high19⟩] }

def tree32 : ProofTree 45 := .leaf leaf32_data

theorem checked32 : CheckTree leSystem30 graph tree32 := by decide +kernel

def tree30 : ProofTree 44 := .split normal30 beta30 tree31 tree32

theorem checked30 : CheckTree leSystem28 graph tree30 := ⟨checked31, checked32⟩

def tree28 : ProofTree 43 := .split normal28 beta28 tree29 tree30

theorem checked28 : CheckTree leSystem26 graph tree28 := ⟨checked29, checked30⟩

def tree26 : ProofTree 42 := .split normal26 beta26 tree27 tree28

theorem checked26 : CheckTree leSystem24 graph tree26 := ⟨checked27, checked28⟩

def tree24 : ProofTree 41 := .split normal24 beta24 tree25 tree26

theorem checked24 : CheckTree geSystem23 graph tree24 := ⟨checked25, checked26⟩

def leaf33_low0 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_high0 : Dual 41 := { den := 2, massCoeff := 4, terms := 8, row := tab [1, 3, 7, 8, 26, 28, 33, 40], coeff := tab [1, 1, 2, 1, 1, 1, 2, 2] }

def leaf33_low1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf33_high1 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf33_low2 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_high2 : Dual 41 := { den := 2, massCoeff := 6, terms := 9, row := tab [1, 3, 8, 24, 27, 28, 35, 38, 40], coeff := tab [3, 1, 1, 2, 1, 3, 1, 5, 4] }

def leaf33_low3 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_high3 : Dual 41 := { den := 2, massCoeff := 4, terms := 8, row := tab [1, 3, 7, 8, 28, 35, 38, 40], coeff := tab [1, 1, 2, 1, 1, 1, 2, 2] }

def leaf33_low4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf33_high4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf33_low5 : Dual 41 := { den := 3, massCoeff := 1, terms := 10, row := tab [1, 7, 8, 26, 27, 28, 31, 38, 39, 40], coeff := tab [1, 3, 1, 1, 1, 1, 1, 3, 1, 3] }

def leaf33_high5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_low6 : Dual 41 := { den := 4, massCoeff := 0, terms := 8, row := tab [3, 7, 21, 28, 30, 33, 39, 40], coeff := tab [1, 4, 1, 1, 1, 2, 1, 3] }

def leaf33_high6 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf33_low7 : Dual 41 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 31, 33], coeff := tab [1, 1, 1] }

def leaf33_high7 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 34, 35], coeff := tab [1, 1, 1] }

def leaf33_low8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf33_high8 : Dual 41 := { den := 1, massCoeff := 0, terms := 5, row := tab [22, 24, 31, 33, 40], coeff := tab [1, 1, 1, 1, 1] }

def leaf33_low9 : Dual 41 := { den := 1, massCoeff := 0, terms := 5, row := tab [22, 24, 28, 33, 40], coeff := tab [1, 1, 1, 1, 1] }

def leaf33_high9 : Dual 41 := { den := 2, massCoeff := 4, terms := 8, row := tab [0, 1, 3, 8, 27, 28, 33, 40], coeff := tab [1, 2, 1, 1, 1, 1, 2, 2] }

def leaf33_low10 : Dual 41 := { den := 2, massCoeff := 2, terms := 8, row := tab [0, 5, 7, 11, 14, 27, 38, 40], coeff := tab [1, 1, 1, 1, 1, 2, 1, 1] }

def leaf33_high10 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf33_low11 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 38, 40], coeff := tab [1, 1, 1] }

def leaf33_high11 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf33_low12 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf33_high12 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 38, 40], coeff := tab [1, 1, 1] }

def leaf33_low13 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf33_high13 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 38, 40], coeff := tab [1, 1, 1] }

def leaf33_data : Leaf 41 := {
  den := 2732023985
  productCount := 71
  products := tab [⟨0, 54, 278359482⟩, ⟨1, 25, 18072240⟩, ⟨1, 39, 555728620⟩, ⟨1, 42, 175343820⟩, ⟨1, 47, 627480410⟩, ⟨1, 54, 555092162⟩, ⟨2, 53, 176824810⟩, ⟨5, 54, 398914922⟩, ⟨9, 14, 523609750⟩, ⟨10, 15, 145666000⟩, ⟨10, 16, 34890610⟩, ⟨10, 54, 58635308⟩, ⟨11, 15, 178568050⟩, ⟨11, 22, 578186470⟩, ⟨11, 38, 530861560⟩, ⟨11, 54, 777344752⟩, ⟨14, 15, 588549660⟩, ⟨14, 19, 191723070⟩, ⟨14, 38, 9248070⟩, ⟨14, 40, 19241280⟩, ⟨15, 19, 283528430⟩, ⟨15, 20, 95340780⟩, ⟨15, 21, 64701540⟩, ⟨15, 25, 169618110⟩, ⟨15, 32, 104588850⟩, ⟨15, 45, 715735850⟩, ⟨17, 17, 985366580⟩, ⟨17, 21, 1364144690⟩, ⟨17, 26, 166832970⟩, ⟨17, 41, 92278800⟩, ⟨17, 42, 70579830⟩, ⟨17, 54, 711193882⟩, ⟨18, 25, 289660⟩, ⟨19, 19, 322705730⟩, ⟨19, 20, 129940450⟩, ⟨19, 38, 449896910⟩, ⟨19, 53, 337898160⟩, ⟨20, 38, 579837360⟩, ⟨20, 47, 222213550⟩, ⟨21, 21, 735354010⟩, ⟨21, 28, 314558880⟩, ⟨21, 41, 222387970⟩, ⟨21, 53, 262042560⟩, ⟨21, 54, 619793702⟩, ⟨22, 22, 249930820⟩, ⟨22, 54, 306462760⟩, ⟨23, 54, 256490692⟩, ⟨24, 54, 31616600⟩, ⟨25, 42, 437632090⟩, ⟨25, 54, 122121732⟩, ⟨26, 52, 499125050⟩, ⟨27, 36, 263995400⟩, ⟨27, 38, 263995400⟩, ⟨28, 29, 198822010⟩, ⟨28, 41, 222387970⟩, ⟨28, 50, 198822010⟩, ⟨29, 53, 340483800⟩, ⟨30, 36, 193279120⟩, ⟨30, 54, 63211572⟩, ⟨36, 38, 386558240⟩, ⟨38, 47, 542866750⟩, ⟨40, 49, 173990420⟩, ⟨41, 52, 58096090⟩, ⟨42, 45, 466444210⟩, ⟨43, 43, 9180950⟩, ⟨44, 54, 196071342⟩, ⟨45, 47, 379176440⟩, ⟨46, 47, 403055740⟩, ⟨49, 52, 102517260⟩, ⟨51, 52, 54492570⟩, ⟨53, 53, 6011480⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨11576, 2⟩, 22692740, leaf33_low0, leaf33_high0⟩, ⟨⟨11326, 8⟩, 129555885, leaf33_low1, leaf33_high1⟩, ⟨⟨11576, 7⟩, 193279120, leaf33_low2, leaf33_high2⟩, ⟨⟨10552, 2⟩, 250938770, leaf33_low3, leaf33_high3⟩, ⟨⟨10302, 9⟩, 60146540, leaf33_low4, leaf33_high4⟩, ⟨⟨5827, 2⟩, 335326235, leaf33_low5, leaf33_high5⟩, ⟨⟨4803, 8⟩, 210397565, leaf33_low6, leaf33_high6⟩, ⟨⟨6624, 0⟩, 258799135, leaf33_low7, leaf33_high7⟩, ⟨⟨9278, 0⟩, 85239050, leaf33_low8, leaf33_high8⟩, ⟨⟨13831, 7⟩, 375987395, leaf33_low9, leaf33_high9⟩, ⟨⟨9246, 0⟩, 349262435, leaf33_low10, leaf33_high10⟩, ⟨⟨13831, 3⟩, 172585590, leaf33_low11, leaf33_high11⟩, ⟨⟨2544, 3⟩, 131997700, leaf33_low12, leaf33_high12⟩, ⟨⟨2480, 3⟩, 155815825, leaf33_low13, leaf33_high13⟩] }

def tree33 : ProofTree 41 := .leaf leaf33_data

theorem checked33 : CheckTree leSystem23 graph tree33 := by decide +kernel

def tree23 : ProofTree 40 := .split normal23 beta23 tree24 tree33

theorem checked23 : CheckTree geSystem22 graph tree23 := ⟨checked24, checked33⟩

def leaf34_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf34_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf34_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf34_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [34, 35, 38], coeff := tab [1, 1, 1] }

def leaf34_low2 : Dual 40 := { den := 2, massCoeff := 2, terms := 8, row := tab [0, 3, 8, 27, 28, 33, 38, 39], coeff := tab [1, 3, 1, 1, 1, 1, 1, 2] }

def leaf34_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf34_low3 : Dual 40 := { den := 2, massCoeff := 0, terms := 4, row := tab [11, 28, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf34_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf34_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf34_high4 : Dual 40 := { den := 2, massCoeff := 2, terms := 4, row := tab [11, 28, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf34_low5 : Dual 40 := { den := 2, massCoeff := 0, terms := 4, row := tab [11, 28, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf34_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf34_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf34_high6 : Dual 40 := { den := 2, massCoeff := 2, terms := 4, row := tab [11, 28, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf34_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf34_high7 : Dual 40 := { den := 2, massCoeff := 2, terms := 4, row := tab [11, 28, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf34_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 33, 35], coeff := tab [1, 1, 1] }

def leaf34_high8 : Dual 40 := { den := 2, massCoeff := 3, terms := 7, row := tab [1, 3, 8, 11, 20, 38, 39], coeff := tab [1, 1, 2, 1, 1, 1, 1] }

def leaf34_data : Leaf 40 := {
  den := 13835
  productCount := 58
  products := tab [⟨1, 22, 1540⟩, ⟨1, 25, 780⟩, ⟨1, 36, 372⟩, ⟨1, 38, 372⟩, ⟨1, 39, 12⟩, ⟨1, 42, 3020⟩, ⟨1, 52, 36⟩, ⟨4, 21, 6072⟩, ⟨10, 17, 940⟩, ⟨10, 19, 538⟩, ⟨10, 48, 6506⟩, ⟨12, 21, 1924⟩, ⟨12, 28, 1144⟩, ⟨12, 29, 1096⟩, ⟨12, 30, 784⟩, ⟨12, 41, 3020⟩, ⟨12, 44, 1924⟩, ⟨13, 53, 3604⟩, ⟨14, 52, 1274⟩, ⟨15, 15, 5302⟩, ⟨15, 17, 4088⟩, ⟨15, 21, 360⟩, ⟨15, 22, 9436⟩, ⟨15, 34, 782⟩, ⟨15, 43, 1564⟩, ⟨15, 46, 360⟩, ⟨15, 48, 674⟩, ⟨16, 22, 1528⟩, ⟨17, 17, 6050⟩, ⟨17, 19, 384⟩, ⟨17, 25, 5644⟩, ⟨17, 41, 384⟩, ⟨17, 47, 2056⟩, ⟨17, 53, 3020⟩, ⟨20, 47, 3244⟩, ⟨20, 53, 1924⟩, ⟨21, 22, 1528⟩, ⟨21, 27, 372⟩, ⟨22, 22, 4916⟩, ⟨22, 25, 5292⟩, ⟨22, 39, 4916⟩, ⟨22, 48, 2598⟩, ⟨22, 52, 1128⟩, ⟨22, 53, 422⟩, ⟨23, 47, 346⟩, ⟨25, 25, 2630⟩, ⟨25, 42, 1534⟩, ⟨25, 53, 2630⟩, ⟨28, 40, 384⟩, ⟨28, 46, 372⟩, ⟨28, 47, 3368⟩, ⟨28, 48, 3404⟩, ⟨35, 52, 928⟩, ⟨41, 49, 2202⟩, ⟨47, 50, 2866⟩, ⟨47, 52, 1282⟩, ⟨50, 53, 928⟩, ⟨52, 52, 310⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨7136, 0⟩, 1101, leaf34_low0, leaf34_high0⟩, ⟨⟨6624, 0⟩, 1952, leaf34_low1, leaf34_high1⟩, ⟨⟨7648, 0⟩, 164, leaf34_low2, leaf34_high2⟩, ⟨⟨13831, 7⟩, 1894, leaf34_low3, leaf34_high3⟩, ⟨⟨2544, 3⟩, 203, leaf34_low4, leaf34_high4⟩, ⟨⟨13831, 3⟩, 2274, leaf34_low5, leaf34_high5⟩, ⟨⟨3448, 7⟩, 2107, leaf34_low6, leaf34_high6⟩, ⟨⟨2424, 7⟩, 912, leaf34_low7, leaf34_high7⟩, ⟨⟨9278, 8⟩, 3228, leaf34_low8, leaf34_high8⟩] }

def tree34 : ProofTree 40 := .leaf leaf34_data

theorem checked34 : CheckTree leSystem22 graph tree34 := by decide +kernel

def tree22 : ProofTree 39 := .split normal22 beta22 tree23 tree34

theorem checked22 : CheckTree geSystem21 graph tree22 := ⟨checked23, checked34⟩

def normal35 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta35 : ℤ := 20

def geSystem35 : LinearSystem 40 := leSystem21.append normal35 beta35

def leSystem35 : LinearSystem 40 := leSystem21.append (fun i => -normal35 i) (-beta35)

def leaf36_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf36_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 33, 38], coeff := tab [1, 1, 1] }

def leaf36_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf36_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf36_low2 : Dual 40 := { den := 7, massCoeff := 1, terms := 11, row := tab [3, 8, 24, 27, 28, 32, 34, 35, 37, 38, 39], coeff := tab [1, 7, 1, 1, 1, 1, 2, 1, 1, 2, 6] }

def leaf36_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf36_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf36_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf36_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf36_high4 : Dual 40 := { den := 3, massCoeff := 3, terms := 5, row := tab [14, 27, 34, 35, 39], coeff := tab [2, 1, 1, 1, 2] }

def leaf36_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf36_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 38], coeff := tab [1, 1, 1] }

def leaf36_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf36_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf36_data : Leaf 40 := {
  den := 1484642
  productCount := 69
  products := tab [⟨1, 20, 181866⟩, ⟨4, 36, 391282⟩, ⟨4, 38, 69884⟩, ⟨4, 52, 391282⟩, ⟨4, 53, 394304⟩, ⟨5, 15, 46032⟩, ⟨5, 22, 56712⟩, ⟨5, 52, 309844⟩, ⟨5, 53, 236022⟩, ⟨9, 47, 11178⟩, ⟨10, 48, 613480⟩, ⟨11, 53, 262972⟩, ⟨12, 17, 511136⟩, ⟨12, 22, 483500⟩, ⟨12, 30, 64404⟩, ⟨12, 36, 117486⟩, ⟨12, 41, 213798⟩, ⟨12, 48, 49220⟩, ⟨12, 52, 91266⟩, ⟨13, 43, 105542⟩, ⟨14, 15, 72982⟩, ⟨14, 38, 153400⟩, ⟨14, 46, 153400⟩, ⟨15, 19, 42900⟩, ⟨15, 20, 125552⟩, ⟨15, 22, 388238⟩, ⟨15, 23, 119434⟩, ⟨15, 36, 391702⟩, ⟨15, 50, 146716⟩, ⟨15, 52, 42988⟩, ⟨16, 47, 3022⟩, ⟨17, 19, 460180⟩, ⟨17, 30, 490682⟩, ⟨17, 49, 26950⟩, ⟨17, 52, 271206⟩, ⟨17, 53, 544184⟩, ⟨19, 20, 185628⟩, ⟨19, 38, 344510⟩, ⟨19, 46, 344510⟩, ⟨19, 52, 124260⟩, ⟨20, 43, 8402⟩, ⟨20, 48, 13868⟩, ⟨21, 53, 195060⟩, ⟨22, 22, 531002⟩, ⟨22, 23, 3552⟩, ⟨22, 38, 149848⟩, ⟨22, 40, 157484⟩, ⟨22, 46, 149848⟩, ⟨22, 48, 73822⟩, ⟨23, 25, 153400⟩, ⟨23, 53, 127812⟩, ⟨25, 26, 179620⟩, ⟨25, 35, 91586⟩, ⟨25, 45, 88034⟩, ⟨25, 48, 89770⟩, ⟨26, 49, 138990⟩, ⟨27, 38, 321398⟩, ⟨28, 28, 306874⟩, ⟨28, 30, 54054⟩, ⟨28, 41, 145358⟩, ⟨28, 44, 59876⟩, ⟨28, 46, 261522⟩, ⟨28, 48, 168910⟩, ⟨28, 49, 195860⟩, ⟨28, 53, 687642⟩, ⟨41, 49, 336794⟩, ⟨41, 53, 138712⟩, ⟨46, 47, 112382⟩, ⟨46, 53, 79656⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 7
  halves := tab [⟨⟨13831, 7⟩, 80718, leaf36_low0, leaf36_high0⟩, ⟨⟨13831, 3⟩, 255568, leaf36_low1, leaf36_high1⟩, ⟨⟨4803, 2⟩, 303724, leaf36_low2, leaf36_high2⟩, ⟨⟨11326, 8⟩, 398741, leaf36_low3, leaf36_high3⟩, ⟨⟨7136, 0⟩, 237892, leaf36_low4, leaf36_high4⟩, ⟨⟨3448, 7⟩, 195641, leaf36_low5, leaf36_high5⟩, ⟨⟨4801, 8⟩, 12358, leaf36_low6, leaf36_high6⟩] }

def tree36 : ProofTree 40 := .leaf leaf36_data

theorem checked36 : CheckTree geSystem35 graph tree36 := by decide +kernel

def normal37 : IVec := tab [0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta37 : ℤ := 20

def geSystem37 : LinearSystem 41 := leSystem35.append normal37 beta37

def leSystem37 : LinearSystem 41 := leSystem35.append (fun i => -normal37 i) (-beta37)

def leaf38_low0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf38_high0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf38_low1 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf38_high1 : Dual 41 := { den := 3, massCoeff := 3, terms := 5, row := tab [13, 27, 34, 35, 40], coeff := tab [2, 1, 1, 1, 2] }

def leaf38_low2 : Dual 41 := { den := 2, massCoeff := 1, terms := 6, row := tab [0, 8, 11, 12, 31, 34], coeff := tab [1, 1, 1, 2, 1, 1] }

def leaf38_high2 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 31, 40], coeff := tab [1, 1, 1] }

def leaf38_low3 : Dual 41 := { den := 3, massCoeff := 0, terms := 5, row := tab [13, 27, 34, 35, 40], coeff := tab [2, 1, 1, 1, 2] }

def leaf38_high3 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf38_low4 : Dual 41 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 31, 40], coeff := tab [1, 1, 1] }

def leaf38_high4 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf38_low5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf38_high5 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf38_low6 : Dual 41 := { den := 7, massCoeff := 1, terms := 11, row := tab [3, 24, 27, 28, 32, 34, 35, 37, 38, 39, 40], coeff := tab [8, 1, 1, 1, 1, 2, 1, 1, 2, 1, 7] }

def leaf38_high6 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 34, 40], coeff := tab [1, 1, 1] }

def leaf38_low7 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf38_high7 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf38_low8 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf38_high8 : Dual 41 := { den := 1, massCoeff := 1, terms := 4, row := tab [28, 33, 34, 38], coeff := tab [1, 2, 1, 1] }

def leaf38_low9 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf38_high9 : Dual 41 := { den := 1, massCoeff := 1, terms := 4, row := tab [28, 34, 38, 40], coeff := tab [1, 1, 1, 2] }

def leaf38_data : Leaf 41 := {
  den := 121755781
  productCount := 77
  products := tab [⟨1, 42, 4744372⟩, ⟨4, 21, 30732410⟩, ⟨5, 52, 20654228⟩, ⟨8, 54, 12480086⟩, ⟨9, 17, 4412614⟩, ⟨10, 48, 12590280⟩, ⟨11, 46, 4569958⟩, ⟨12, 22, 68375424⟩, ⟨12, 36, 30018984⟩, ⟨12, 41, 7808174⟩, ⟨12, 42, 37508⟩, ⟨13, 14, 736406⟩, ⟨13, 15, 31410016⟩, ⟨13, 49, 5010580⟩, ⟨14, 22, 14879186⟩, ⟨14, 23, 3833552⟩, ⟨14, 27, 31423504⟩, ⟨14, 28, 685410⟩, ⟨14, 41, 7704612⟩, ⟨15, 15, 24432562⟩, ⟨15, 22, 59496228⟩, ⟨15, 27, 19155264⟩, ⟨15, 36, 26731550⟩, ⟨15, 38, 4569958⟩, ⟨15, 45, 157932⟩, ⟨15, 48, 6967618⟩, ⟨15, 49, 6967618⟩, ⟨15, 51, 9248424⟩, ⟨16, 22, 14498404⟩, ⟨17, 17, 28420278⟩, ⟨17, 27, 23697736⟩, ⟨17, 36, 10622082⟩, ⟨17, 51, 7877604⟩, ⟨17, 52, 48556178⟩, ⟨17, 54, 15660490⟩, ⟨18, 22, 9081754⟩, ⟨19, 20, 3908568⟩, ⟨19, 44, 11381448⟩, ⟨19, 46, 3209670⟩, ⟨20, 22, 12266894⟩, ⟨20, 48, 3796044⟩, ⟨20, 53, 685410⟩, ⟨21, 22, 19068362⟩, ⟨21, 27, 8563014⟩, ⟨22, 28, 3313154⟩, ⟨22, 30, 7696936⟩, ⟨22, 33, 8332116⟩, ⟨22, 34, 5797432⟩, ⟨23, 27, 4660268⟩, ⟨24, 54, 7382062⟩, ⟨25, 25, 9281574⟩, ⟨25, 26, 12154734⟩, ⟨25, 37, 3871060⟩, ⟨25, 38, 4569958⟩, ⟨25, 48, 37508⟩, ⟨25, 54, 7382062⟩, ⟨27, 27, 6923542⟩, ⟨27, 38, 15168020⟩, ⟨27, 41, 31861260⟩, ⟨27, 42, 6709038⟩, ⟨27, 48, 20438554⟩, ⟨27, 50, 3902746⟩, ⟨28, 48, 18379398⟩, ⟨28, 54, 25571592⟩, ⟨30, 53, 685410⟩, ⟨33, 53, 7192194⟩, ⟨37, 53, 22261668⟩, ⟨38, 43, 5784494⟩, ⟨38, 45, 13376582⟩, ⟨38, 47, 4236666⟩, ⟨39, 54, 4050002⟩, ⟨42, 53, 12949616⟩, ⟨44, 48, 10354452⟩, ⟨45, 47, 12117226⟩, ⟨46, 52, 4569958⟩, ⟨50, 54, 23731034⟩, ⟨52, 52, 28656066⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 7⟩, 24259335, leaf38_low0, leaf38_high0⟩, ⟨⟨7136, 0⟩, 5769082, leaf38_low1, leaf38_high1⟩, ⟨⟨9735, 3⟩, 6505782, leaf38_low2, leaf38_high2⟩, ⟨⟨9246, 0⟩, 16108417, leaf38_low3, leaf38_high3⟩, ⟨⟨6640, 3⟩, 4212372, leaf38_low4, leaf38_high4⟩, ⟨⟨4801, 8⟩, 17700476, leaf38_low5, leaf38_high5⟩, ⟨⟨2544, 3⟩, 14191385, leaf38_low6, leaf38_high6⟩, ⟨⟨11326, 8⟩, 16325091, leaf38_low7, leaf38_high7⟩, ⟨⟨3448, 7⟩, 8827965, leaf38_low8, leaf38_high8⟩, ⟨⟨3432, 7⟩, 7855876, leaf38_low9, leaf38_high9⟩] }

def tree38 : ProofTree 41 := .leaf leaf38_data

theorem checked38 : CheckTree geSystem37 graph tree38 := by decide +kernel

def normal39 : IVec := tab [0, 0, 0, 0, 11729, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta39 : ℤ := 30161

def geSystem39 : LinearSystem 42 := leSystem37.append normal39 beta39

def leSystem39 : LinearSystem 42 := leSystem37.append (fun i => -normal39 i) (-beta39)

def normal40 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta40 : ℤ := 20

def geSystem40 : LinearSystem 43 := geSystem39.append normal40 beta40

def leSystem40 : LinearSystem 43 := geSystem39.append (fun i => -normal40 i) (-beta40)

def leaf41_low0 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 33, 38], coeff := tab [1, 1, 1] }

def leaf41_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf41_low1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf41_high1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf41_low2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf41_high2 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf41_data : Leaf 43 := {
  den := 5
  productCount := 17
  products := tab [⟨15, 56, 1⟩, ⟨16, 16, 3⟩, ⟨16, 27, 6⟩, ⟨16, 56, 4⟩, ⟨19, 21, 4⟩, ⟨19, 56, 2⟩, ⟨21, 21, 1⟩, ⟨21, 41, 4⟩, ⟨21, 56, 3⟩, ⟨22, 22, 1⟩, ⟨22, 25, 4⟩, ⟨22, 46, 4⟩, ⟨26, 56, 2⟩, ⟨27, 27, 3⟩, ⟨27, 56, 4⟩, ⟨44, 56, 1⟩, ⟨53, 56, 2⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 3
  halves := tab [⟨⟨4743, 13⟩, 2, leaf41_low0, leaf41_high0⟩, ⟨⟨4801, 1⟩, 1, leaf41_low1, leaf41_high1⟩, ⟨⟨4801, 8⟩, 2, leaf41_low2, leaf41_high2⟩] }

def tree41 : ProofTree 43 := .leaf leaf41_data

theorem checked41 : CheckTree geSystem40 graph tree41 := by decide +kernel

def leaf42_low0 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf42_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 33, 38], coeff := tab [1, 1, 1] }

def leaf42_low1 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf42_high1 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf42_low2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf42_high2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf42_low3 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf42_high3 : Dual 43 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf42_low4 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf42_high4 : Dual 43 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf42_low5 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf42_high5 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_low6 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf42_high6 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf42_low7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf42_high7 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_low8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_high8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf42_low9 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [26, 33, 34], coeff := tab [1, 1, 1] }

def leaf42_high9 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf42_low10 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf42_high10 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf42_low11 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf42_high11 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf42_low12 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf42_high12 : Dual 43 := { den := 3, massCoeff := 4, terms := 7, row := tab [0, 3, 5, 8, 26, 28, 31], coeff := tab [1, 1, 2, 1, 1, 1, 1] }

def leaf42_low13 : Dual 43 := { den := 2, massCoeff := 2, terms := 5, row := tab [1, 3, 8, 27, 28], coeff := tab [1, 1, 3, 1, 1] }

def leaf42_high13 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf42_low14 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf42_high14 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf42_low15 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf42_high15 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf42_low16 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf42_high16 : Dual 43 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 33], coeff := tab [1, 1] }

def leaf42_data : Leaf 43 := {
  den := 13571540711129587768
  productCount := 69
  products := tab [⟨1, 16, 1135121261177329716⟩, ⟨1, 48, 1097651871057543814⟩, ⟨5, 15, 2594733675024945828⟩, ⟨5, 28, 215922742323375416⟩, ⟨5, 44, 497922376157119344⟩, ⟨6, 41, 938596577314534674⟩, ⟨9, 28, 868746225602744774⟩, ⟨9, 49, 1774497147374207002⟩, ⟨10, 17, 2711145131872027628⟩, ⟨10, 28, 511728560795721588⟩, ⟨10, 52, 1724643146978158696⟩, ⟨11, 28, 734017041724635448⟩, ⟨11, 46, 497922376157119344⟩, ⟨12, 40, 896940417751348916⟩, ⟨12, 41, 865582778877780294⟩, ⟨12, 48, 675465790274229442⟩, ⟨12, 56, 1882944487540567408⟩, ⟨14, 14, 1279362011348893534⟩, ⟨14, 19, 49165235826904992⟩, ⟨15, 15, 1747085874549064430⟩, ⟨15, 55, 19516211565760⟩, ⟨16, 43, 228905645454799040⟩, ⟨17, 17, 1909411864924620914⟩, ⟨17, 19, 2884095009339729428⟩, ⟨17, 25, 3392588744367279520⟩, ⟨17, 36, 2711145131872027628⟩, ⟨17, 41, 785541068112136694⟩, ⟨17, 48, 389663367410658304⟩, ⟨19, 19, 490072787620978498⟩, ⟨19, 20, 968057695346463688⟩, ⟨19, 26, 83205157490608080⟩, ⟨19, 38, 849493486667552860⟩, ⟨19, 46, 620587841212753820⟩, ⟨19, 47, 368176245072199026⟩, ⟨19, 55, 39032423131520⟩, ⟨20, 45, 893593949858011080⟩, ⟨21, 21, 1571248137349763344⟩, ⟨21, 27, 734017041724635448⟩, ⟨21, 41, 134729183878109326⟩, ⟨21, 48, 228905645454799040⟩, ⟨21, 55, 350727614938816⟩, ⟨22, 22, 2548064264741265904⟩, ⟨22, 25, 3080892394176475456⟩, ⟨22, 39, 4618795591887209272⟩, ⟨22, 47, 614477458957843182⟩, ⟨22, 48, 36009652327158760⟩, ⟨25, 37, 2804376790803624040⟩, ⟨25, 42, 588211953563655480⟩, ⟨25, 45, 568187092351692872⟩, ⟨25, 55, 19516211565760⟩, ⟨26, 47, 3515836851226498458⟩, ⟨26, 52, 1760085660516508828⟩, ⟨27, 38, 2502169725546908256⟩, ⟨28, 28, 823424910986525652⟩, ⟨28, 44, 1395921899219460056⟩, ⟨36, 41, 1608575775688897176⟩, ⟨36, 47, 517750901109424212⟩, ⟨36, 55, 213331888954464⟩, ⟨37, 47, 2847427851152199950⟩, ⟨37, 53, 2197412338539781162⟩, ⟨39, 49, 228905645454799040⟩, ⟨41, 52, 500438107762642020⟩, ⟨42, 45, 699804439692609752⟩, ⟨42, 53, 350651926201484742⟩, ⟨47, 50, 1411344850967435292⟩, ⟨47, 54, 1815452789182511136⟩, ⟨48, 49, 2766677249817095652⟩, ⟨52, 52, 851694055463735478⟩, ⟨52, 55, 193815677388704⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 17
  halves := tab [⟨⟨13831, 7⟩, 320206902363042130, leaf42_low0, leaf42_high0⟩, ⟨⟨13831, 3⟩, 1035365663572971684, leaf42_low1, leaf42_high1⟩, ⟨⟨4803, 2⟩, 1895297473777874526, leaf42_low2, leaf42_high2⟩, ⟨⟨3448, 7⟩, 1927849606895393854, leaf42_low3, leaf42_high3⟩, ⟨⟨2424, 7⟩, 961461805874182758, leaf42_low4, leaf42_high4⟩, ⟨⟨4803, 8⟩, 941472243770283704, leaf42_low5, leaf42_high5⟩, ⟨⟨7136, 0⟩, 549789638546236520, leaf42_low6, leaf42_high6⟩, ⟨⟨4801, 8⟩, 984880723694823599, leaf42_low7, leaf42_high7⟩, ⟨⟨11326, 9⟩, 566830761692351287, leaf42_low8, leaf42_high8⟩, ⟨⟨9246, 0⟩, 1823318275946101254, leaf42_low9, leaf42_high9⟩, ⟨⟨11326, 8⟩, 289151408675809353, leaf42_low10, leaf42_high10⟩, ⟨⟨11576, 2⟩, 891958601541737408, leaf42_low11, leaf42_high11⟩, ⟨⟨11806, 0⟩, 156055401472703560, leaf42_low12, leaf42_high12⟩, ⟨⟨4321, 8⟩, 30358452760630105, leaf42_low13, leaf42_high13⟩, ⟨⟨2424, 13⟩, 785624068674881672, leaf42_low14, leaf42_high14⟩, ⟨⟨11324, 8⟩, 255864280397860794, leaf42_low15, leaf42_high15⟩, ⟨⟨9790, 8⟩, 156055401472703560, leaf42_low16, leaf42_high16⟩] }

def tree42 : ProofTree 43 := .leaf leaf42_data

theorem checked42 : CheckTree leSystem40 graph tree42 := by decide +kernel

def tree40 : ProofTree 42 := .split normal40 beta40 tree41 tree42

theorem checked40 : CheckTree geSystem39 graph tree40 := ⟨checked41, checked42⟩

def normal43 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta43 : ℤ := 20

def geSystem43 : LinearSystem 43 := leSystem39.append normal43 beta43

def leSystem43 : LinearSystem 43 := leSystem39.append (fun i => -normal43 i) (-beta43)

def leaf44_low0 : Dual 43 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 33, 38], coeff := tab [1, 1, 1] }

def leaf44_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf44_low1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf44_high1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf44_low2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf44_high2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf44_low3 : Dual 43 := { den := 1, massCoeff := -1, terms := 3, row := tab [23, 33, 38], coeff := tab [1, 1, 1] }

def leaf44_high3 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf44_low4 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf44_high4 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf44_low5 : Dual 43 := { den := 3, massCoeff := 0, terms := 6, row := tab [0, 5, 8, 11, 29, 35], coeff := tab [1, 2, 1, 1, 2, 1] }

def leaf44_high5 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf44_data : Leaf 43 := {
  den := 1065995091180
  productCount := 36
  products := tab [⟨5, 56, 255710966400⟩, ⟨6, 56, 267554910600⟩, ⟨7, 56, 267554910600⟩, ⟨8, 56, 267554910600⟩, ⟨11, 56, 255710966400⟩, ⟨13, 41, 47377559608⟩, ⟨14, 46, 142132678824⟩, ⟨15, 41, 402709256668⟩, ⟨17, 56, 267554910600⟩, ⟨18, 46, 248732187942⟩, ⟨19, 19, 639597054708⟩, ⟨19, 21, 852796072944⟩, ⟨19, 25, 450086816276⟩, ⟨19, 26, 829107293140⟩, ⟨19, 46, 532997545590⟩, ⟨19, 52, 829107293140⟩, ⟨19, 56, 639597054708⟩, ⟨21, 21, 213199018236⟩, ⟨22, 22, 213199018236⟩, ⟨22, 25, 852796072944⟩, ⟨25, 25, 414553646570⟩, ⟨25, 41, 604063885002⟩, ⟨25, 52, 225043408138⟩, ⟨25, 56, 639597054708⟩, ⟨26, 26, 225043408138⟩, ⟨26, 52, 225043408138⟩, ⟨27, 56, 11844389902⟩, ⟨35, 46, 106599509118⟩, ⟨37, 46, 142132678824⟩, ⟨38, 41, 177665848530⟩, ⟨41, 41, 189510238432⟩, ⟨41, 51, 225043408138⟩, ⟨46, 47, 497464375884⟩, ⟨46, 49, 106599509118⟩, ⟨46, 52, 142132678824⟩, ⟨55, 56, 1009838⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 6
  halves := tab [⟨⟨4743, 13⟩, 106599509118, leaf44_low0, leaf44_high0⟩, ⟨⟨4801, 1⟩, 106599509118, leaf44_low1, leaf44_high1⟩, ⟨⟨4739, 6⟩, 106599509118, leaf44_low2, leaf44_high2⟩, ⟨⟨12807, 7⟩, 319798527354, leaf44_low3, leaf44_high3⟩, ⟨⟨4801, 8⟩, 313876332403, leaf44_low4, leaf44_high4⟩, ⟨⟨5056, 0⟩, 112521704069, leaf44_low5, leaf44_high5⟩] }

def tree44 : ProofTree 43 := .leaf leaf44_data

theorem checked44 : CheckTree geSystem43 graph tree44 := by decide +kernel

def leaf45_low0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf45_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf45_low1 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf45_high1 : Dual 43 := { den := 11729, massCoeff := 11729, terms := 2, row := tab [3, 41], coeff := tab [11729, 1] }

def leaf45_low2 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf45_high2 : Dual 43 := { den := 11729, massCoeff := 11729, terms := 2, row := tab [13, 41], coeff := tab [11729, 1] }

def leaf45_low3 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf45_high3 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf45_low4 : Dual 43 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 31, 33], coeff := tab [1, 1, 1] }

def leaf45_high4 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf45_low5 : Dual 43 := { den := 11729, massCoeff := 0, terms := 2, row := tab [13, 41], coeff := tab [11729, 1] }

def leaf45_high5 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf45_low6 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf45_high6 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf45_low7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf45_high7 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf45_low8 : Dual 43 := { den := 11729, massCoeff := 0, terms := 2, row := tab [3, 41], coeff := tab [11729, 1] }

def leaf45_high8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf45_low9 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf45_high9 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf45_low10 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf45_high10 : Dual 43 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 33, 34], coeff := tab [1, 1, 1] }

def leaf45_low11 : Dual 43 := { den := 1, massCoeff := -1, terms := 3, row := tab [32, 33, 38], coeff := tab [1, 1, 1] }

def leaf45_high11 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf45_data : Leaf 43 := {
  den := 1304949868590296302
  productCount := 64
  products := tab [⟨2, 17, 62472814169000032⟩, ⟨4, 36, 91835445870259098⟩, ⟨9, 49, 91855155094557450⟩, ⟨10, 22, 260906937887659480⟩, ⟨10, 27, 91835445870259098⟩, ⟨10, 41, 20538865752932022⟩, ⟨12, 22, 409829244783363004⟩, ⟨12, 27, 97639804056573088⟩, ⟨12, 41, 58687022830661058⟩, ⟨12, 55, 8324648653472⟩, ⟨12, 56, 163189474810632614⟩, ⟨14, 15, 23835181157879954⟩, ⟨14, 38, 26066316296311134⟩, ⟨14, 46, 88539130465311166⟩, ⟨15, 15, 266502833690769670⟩, ⟨15, 21, 62472814169000032⟩, ⟨15, 23, 23835181157879954⟩, ⟨15, 36, 137716392248787940⟩, ⟨15, 38, 87814894794596852⟩, ⟨15, 42, 66249590320114138⟩, ⟨15, 46, 25342080625596820⟩, ⟨15, 48, 90084771477994092⟩, ⟨16, 47, 177817598945273648⟩, ⟨17, 17, 297833617354722410⟩, ⟨17, 19, 104723088676599624⟩, ⟨17, 22, 176796746407326104⟩, ⟨17, 36, 315680095474246444⟩, ⟨17, 41, 104723088676599624⟩, ⟨17, 52, 331829242117299548⟩, ⟨19, 20, 102972414284334618⟩, ⟨19, 38, 183345049488652760⟩, ⟨19, 46, 120872235319652728⟩, ⟨20, 45, 91835445870259098⟩, ⟨20, 47, 210217668782995504⟩, ⟨21, 22, 62472814169000032⟩, ⟨21, 27, 413494728222527608⟩, ⟨21, 54, 9600843561726448⟩, ⟨22, 22, 319952935688572712⟩, ⟨22, 55, 36072603954664⟩, ⟨25, 26, 167195902845599656⟩, ⟨25, 32, 27458890795210518⟩, ⟨25, 34, 35166989887573056⟩, ⟨25, 36, 35013923373789514⟩, ⟨25, 38, 62472814169000032⟩, ⟨25, 41, 124473880379447604⟩, ⟨25, 42, 62625880682783574⟩, ⟨25, 45, 139737012050389138⟩, ⟨25, 53, 163189474810632614⟩, ⟨26, 47, 236265954704856902⟩, ⟨27, 28, 351021914053527576⟩, ⟨27, 38, 91835445870259098⟩, ⟨28, 46, 442857359923786674⟩, ⟨28, 47, 270067041551427612⟩, ⟨28, 52, 279667885113154060⟩, ⟨28, 55, 29927693243544⟩, ⟨36, 47, 66249590320114138⟩, ⟨37, 53, 378877145313960790⟩, ⟨38, 48, 26066316296311134⟩, ⟨38, 52, 26066316296311134⟩, ⟨44, 52, 151011944634311198⟩, ⟨45, 47, 144410799610299452⟩, ⟨46, 48, 88539130465311166⟩, ⟨47, 54, 177817598945273648⟩, ⟨52, 52, 177817598945273648⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 7⟩, 80841037184903381, leaf45_low0, leaf45_high0⟩, ⟨⟨13831, 3⟩, 108235417636719857, leaf45_low1, leaf45_high1⟩, ⟨⟨7136, 0⟩, 45927577547278725, leaf45_low2, leaf45_high2⟩, ⟨⟨4803, 2⟩, 221428679961893337, leaf45_low3, leaf45_high3⟩, ⟨⟨6624, 0⟩, 116487023803386244, leaf45_low4, leaf45_high4⟩, ⟨⟨9246, 0⟩, 162013164353460024, leaf45_low5, leaf45_high5⟩, ⟨⟨4801, 8⟩, 110441846305619352, leaf45_low6, leaf45_high6⟩, ⟨⟨11326, 8⟩, 49534621538667004, leaf45_low7, leaf45_high7⟩, ⟨⟨2544, 3⟩, 40681391040641348, leaf45_low8, leaf45_high8⟩, ⟨⟨11576, 2⟩, 152574991431111801, leaf45_low9, leaf45_high9⟩, ⟨⟨3448, 7⟩, 101941957620792391, leaf45_low10, leaf45_high10⟩, ⟨⟨2424, 7⟩, 114842160165822838, leaf45_low11, leaf45_high11⟩] }

def tree45 : ProofTree 43 := .leaf leaf45_data

theorem checked45 : CheckTree leSystem43 graph tree45 := by decide +kernel

def tree43 : ProofTree 42 := .split normal43 beta43 tree44 tree45

theorem checked43 : CheckTree leSystem39 graph tree43 := ⟨checked44, checked45⟩

def tree39 : ProofTree 41 := .split normal39 beta39 tree40 tree43

theorem checked39 : CheckTree leSystem37 graph tree39 := ⟨checked40, checked43⟩

def tree37 : ProofTree 40 := .split normal37 beta37 tree38 tree39

theorem checked37 : CheckTree leSystem35 graph tree37 := ⟨checked38, checked39⟩

def tree35 : ProofTree 39 := .split normal35 beta35 tree36 tree37

theorem checked35 : CheckTree leSystem21 graph tree35 := ⟨checked36, checked37⟩

def tree21 : ProofTree 38 := .split normal21 beta21 tree22 tree35

theorem checked21 : CheckTree leSystem19 graph tree21 := ⟨checked22, checked35⟩

def tree19 : ProofTree 37 := .split normal19 beta19 tree20 tree21

theorem checked19 : CheckTree leSystem17 graph tree19 := ⟨checked20, checked21⟩

def tree17 : ProofTree 36 := .split normal17 beta17 tree18 tree19

theorem checked17 : CheckTree leSystem13 graph tree17 := ⟨checked18, checked19⟩

def tree13 : ProofTree 35 := .split normal13 beta13 tree14 tree17

theorem checked13 : CheckTree leSystem3 graph tree13 := ⟨checked14, checked17⟩

def tree3 : ProofTree 34 := .split normal3 beta3 tree4 tree13

theorem checked3 : CheckTree geSystem2 graph tree3 := ⟨checked4, checked13⟩

def normal46 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta46 : ℤ := 20

def geSystem46 : LinearSystem 35 := leSystem2.append normal46 beta46

def leSystem46 : LinearSystem 35 := leSystem2.append (fun i => -normal46 i) (-beta46)

def leaf47_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf47_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf47_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf47_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf47_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [5], coeff := tab [1] }

def leaf47_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf47_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf47_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf47_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf47_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf47_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf47_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf47_data : Leaf 35 := {
  den := 100
  productCount := 42
  products := tab [⟨0, 47, 28⟩, ⟨1, 46, 24⟩, ⟨2, 47, 4⟩, ⟨9, 22, 42⟩, ⟨9, 23, 14⟩, ⟨9, 36, 18⟩, ⟨9, 48, 8⟩, ⟨13, 41, 2⟩, ⟨14, 48, 12⟩, ⟨15, 19, 42⟩, ⟨15, 41, 44⟩, ⟨16, 25, 46⟩, ⟨17, 48, 20⟩, ⟨19, 19, 60⟩, ⟨19, 21, 38⟩, ⟨19, 25, 32⟩, ⟨19, 26, 42⟩, ⟨19, 46, 42⟩, ⟨19, 47, 28⟩, ⟨19, 48, 34⟩, ⟨20, 48, 16⟩, ⟨21, 21, 20⟩, ⟨22, 22, 20⟩, ⟨22, 25, 80⟩, ⟨22, 46, 20⟩, ⟨22, 48, 36⟩, ⟨24, 48, 4⟩, ⟨25, 26, 14⟩, ⟨25, 27, 46⟩, ⟨25, 44, 14⟩, ⟨25, 48, 80⟩, ⟨26, 41, 28⟩, ⟨26, 47, 14⟩, ⟨27, 46, 6⟩, ⟨28, 48, 20⟩, ⟨30, 48, 4⟩, ⟨31, 48, 12⟩, ⟨35, 46, 6⟩, ⟨38, 41, 2⟩, ⟨39, 46, 6⟩, ⟨46, 46, 30⟩, ⟨46, 48, 26⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 6
  halves := tab [⟨⟨4739, 6⟩, 20, leaf47_low0, leaf47_high0⟩, ⟨⟨4801, 8⟩, 10, leaf47_low1, leaf47_high1⟩, ⟨⟨4544, 0⟩, 16, leaf47_low2, leaf47_high2⟩, ⟨⟨4289, 8⟩, 14, leaf47_low3, leaf47_high3⟩, ⟨⟨4743, 13⟩, 25, leaf47_low4, leaf47_high4⟩, ⟨⟨12807, 7⟩, 15, leaf47_low5, leaf47_high5⟩] }

def tree47 : ProofTree 35 := .leaf leaf47_data

theorem checked47 : CheckTree geSystem46 graph tree47 := by decide +kernel

def normal48 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]

def beta48 : ℤ := 20

def geSystem48 : LinearSystem 36 := leSystem46.append normal48 beta48

def leSystem48 : LinearSystem 36 := leSystem46.append (fun i => -normal48 i) (-beta48)

def leaf49_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf49_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf49_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf49_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf49_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf49_low3 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf49_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf49_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf49_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf49_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf49_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf49_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf49_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf49_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf49_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf49_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf49_low10 : Dual 36 := { den := 2, massCoeff := 1, terms := 6, row := tab [0, 5, 8, 11, 29, 33], coeff := tab [1, 2, 1, 1, 1, 1] }

def leaf49_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_high11 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf49_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_high12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf49_low13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_high13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf49_low14 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_high14 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf49_data : Leaf 36 := {
  den := 2582288
  productCount := 69
  products := tab [⟨1, 25, 90644⟩, ⟨1, 42, 513896⟩, ⟨4, 36, 23936⟩, ⟨5, 14, 17360⟩, ⟨5, 19, 239628⟩, ⟨5, 44, 405176⟩, ⟨5, 47, 34128⟩, ⟨9, 17, 135654⟩, ⟨9, 21, 135942⟩, ⟨9, 36, 98438⟩, ⟨10, 17, 1345400⟩, ⟨10, 28, 164490⟩, ⟨10, 44, 464848⟩, ⟨10, 47, 1115360⟩, ⟨10, 49, 21384⟩, ⟨11, 46, 439304⟩, ⟨12, 47, 356082⟩, ⟨12, 48, 340536⟩, ⟨14, 14, 8680⟩, ⟨14, 19, 290828⟩, ⟨14, 21, 17056⟩, ⟨14, 38, 17072⟩, ⟨15, 15, 855552⟩, ⟨15, 19, 34716⟩, ⟨15, 22, 853632⟩, ⟨15, 35, 107032⟩, ⟨15, 46, 50192⟩, ⟨15, 47, 134976⟩, ⟨17, 17, 383936⟩, ⟨17, 19, 464668⟩, ⟨17, 21, 146944⟩, ⟨17, 25, 670552⟩, ⟨17, 36, 1373344⟩, ⟨17, 47, 304758⟩, ⟨19, 20, 537572⟩, ⟨19, 23, 34128⟩, ⟨19, 25, 11556⟩, ⟨19, 38, 818716⟩, ⟨19, 46, 196732⟩, ⟨20, 25, 17072⟩, ⟨21, 21, 143132⟩, ⟨21, 22, 106944⟩, ⟨21, 27, 140784⟩, ⟨21, 47, 270918⟩, ⟨21, 49, 650016⟩, ⟨22, 22, 660840⟩, ⟨22, 25, 698680⟩, ⟨22, 28, 288⟩, ⟨22, 39, 790800⟩, ⟨23, 36, 134976⟩, ⟨23, 38, 134976⟩, ⟨25, 25, 11556⟩, ⟨25, 28, 377826⟩, ⟨25, 37, 709312⟩, ⟨25, 42, 51200⟩, ⟨25, 44, 16064⟩, ⟨25, 47, 134976⟩, ⟨26, 28, 118886⟩, ⟨27, 38, 21384⟩, ⟨28, 28, 349664⟩, ⟨28, 40, 51184⟩, ⟨28, 44, 116932⟩, ⟨28, 47, 253862⟩, ⟨28, 48, 89600⟩, ⟨35, 38, 11968⟩, ⟨36, 36, 137528⟩, ⟨36, 38, 134976⟩, ⟨36, 47, 98438⟩, ⟨38, 41, 77054⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 7⟩, 500688, leaf49_low0, leaf49_high0⟩, ⟨⟨13831, 3⟩, 191968, leaf49_low1, leaf49_high1⟩, ⟨⟨3448, 7⟩, 96834, leaf49_low2, leaf49_high2⟩, ⟨⟨3448, 13⟩, 71566, leaf49_low3, leaf49_high3⟩, ⟨⟨4803, 8⟩, 201598, leaf49_low4, leaf49_high4⟩, ⟨⟨2424, 7⟩, 237692, leaf49_low5, leaf49_high5⟩, ⟨⟨11576, 6⟩, 1276, leaf49_low6, leaf49_high6⟩, ⟨⟨11576, 2⟩, 350968, leaf49_low7, leaf49_high7⟩, ⟨⟨4801, 8⟩, 149133, leaf49_low8, leaf49_high8⟩, ⟨⟨7136, 0⟩, 383936, leaf49_low9, leaf49_high9⟩, ⟨⟨5056, 0⟩, 1229, leaf49_low10, leaf49_high10⟩, ⟨⟨11326, 8⟩, 181287, leaf49_low11, leaf49_high11⟩, ⟨⟨11326, 0⟩, 127193, leaf49_low12, leaf49_high12⟩, ⟨⟨9278, 0⟩, 39192, leaf49_low13, leaf49_high13⟩, ⟨⟨11294, 0⟩, 47728, leaf49_low14, leaf49_high14⟩] }

def tree49 : ProofTree 36 := .leaf leaf49_data

theorem checked49 : CheckTree geSystem48 graph tree49 := by decide +kernel

def leaf50_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf50_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf50_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf50_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf50_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_low3 : Dual 36 := { den := 2, massCoeff := 1, terms := 7, row := tab [8, 11, 13, 22, 24, 32, 35], coeff := tab [1, 3, 1, 1, 1, 1, 1] }

def leaf50_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf50_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf50_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf50_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf50_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf50_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf50_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf50_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf50_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf50_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf50_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf50_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf50_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf50_low11 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf50_high11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf50_low12 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf50_high12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf50_data : Leaf 36 := {
  den := 1323
  productCount := 45
  products := tab [⟨1, 25, 318⟩, ⟨1, 37, 260⟩, ⟨2, 17, 14⟩, ⟨4, 36, 116⟩, ⟨4, 38, 116⟩, ⟨5, 15, 174⟩, ⟨5, 44, 130⟩, ⟨6, 27, 158⟩, ⟨10, 17, 680⟩, ⟨10, 19, 78⟩, ⟨10, 22, 162⟩, ⟨10, 27, 116⟩, ⟨10, 44, 130⟩, ⟨10, 47, 534⟩, ⟨11, 46, 130⟩, ⟨12, 48, 246⟩, ⟨14, 15, 174⟩, ⟨15, 15, 390⟩, ⟨15, 21, 130⟩, ⟨15, 22, 370⟩, ⟨15, 25, 50⟩, ⟨15, 26, 174⟩, ⟨15, 47, 174⟩, ⟨17, 17, 130⟩, ⟨17, 27, 260⟩, ⟨17, 36, 406⟩, ⟨17, 49, 260⟩, ⟨19, 20, 260⟩, ⟨19, 38, 160⟩, ⟨19, 44, 30⟩, ⟨21, 22, 130⟩, ⟨21, 27, 390⟩, ⟨22, 22, 374⟩, ⟨22, 25, 348⟩, ⟨22, 39, 390⟩, ⟨25, 25, 104⟩, ⟨25, 26, 260⟩, ⟨25, 36, 130⟩, ⟨25, 38, 130⟩, ⟨25, 47, 260⟩, ⟨27, 28, 260⟩, ⟨28, 28, 188⟩, ⟨28, 44, 360⟩, ⟨28, 46, 58⟩, ⟨28, 49, 260⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 7⟩, 145, leaf50_low0, leaf50_high0⟩, ⟨⟨13831, 3⟩, 65, leaf50_low1, leaf50_high1⟩, ⟨⟨4803, 2⟩, 115, leaf50_low2, leaf50_high2⟩, ⟨⟨9735, 3⟩, 57, leaf50_low3, leaf50_high3⟩, ⟨⟨11326, 8⟩, 41, leaf50_low4, leaf50_high4⟩, ⟨⟨9246, 0⟩, 154, leaf50_low5, leaf50_high5⟩, ⟨⟨4803, 8⟩, 94, leaf50_low6, leaf50_high6⟩, ⟨⟨6640, 3⟩, 125, leaf50_low7, leaf50_high7⟩, ⟨⟨4801, 8⟩, 146, leaf50_low8, leaf50_high8⟩, ⟨⟨6624, 0⟩, 5, leaf50_low9, leaf50_high9⟩, ⟨⟨11576, 2⟩, 169, leaf50_low10, leaf50_high10⟩, ⟨⟨3448, 7⟩, 83, leaf50_low11, leaf50_high11⟩, ⟨⟨2424, 7⟩, 124, leaf50_low12, leaf50_high12⟩] }

def tree50 : ProofTree 36 := .leaf leaf50_data

theorem checked50 : CheckTree leSystem48 graph tree50 := by decide +kernel

def tree48 : ProofTree 35 := .split normal48 beta48 tree49 tree50

theorem checked48 : CheckTree leSystem46 graph tree48 := ⟨checked49, checked50⟩

def tree46 : ProofTree 34 := .split normal46 beta46 tree47 tree48

theorem checked46 : CheckTree leSystem2 graph tree46 := ⟨checked47, checked48⟩

def tree2 : ProofTree 33 := .split normal2 beta2 tree3 tree46

theorem checked2 : CheckTree geSystem1 graph tree2 := ⟨checked3, checked46⟩

def normal51 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1]

def beta51 : ℤ := 20

def geSystem51 : LinearSystem 34 := leSystem1.append normal51 beta51

def leSystem51 : LinearSystem 34 := leSystem1.append (fun i => -normal51 i) (-beta51)

def normal52 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta52 : ℤ := 20

def geSystem52 : LinearSystem 35 := geSystem51.append normal52 beta52

def leSystem52 : LinearSystem 35 := geSystem51.append (fun i => -normal52 i) (-beta52)

def normal53 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta53 : ℤ := 20

def geSystem53 : LinearSystem 36 := geSystem52.append normal53 beta53

def leSystem53 : LinearSystem 36 := geSystem52.append (fun i => -normal53 i) (-beta53)

def leaf54_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf54_low1 : Dual 36 := { den := 5, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf54_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf54_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf54_low3 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf54_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf54_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf54_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf54_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf54_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf54_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf54_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf54_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 3, row := tab [31, 32, 33], coeff := tab [1, 1, 1] }

def leaf54_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf54_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf54_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf54_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_high9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf54_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf54_high11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_data : Leaf 36 := {
  den := 808440013522688505227161952264614276496175631309884240369719345849593105325738949327484192984379115000
  productCount := 76
  products := tab [⟨0, 46, 14407875158985619739970028985263031215558237309395539762363357136735798290203473469626995847165664800⟩, ⟨2, 38, 7428256207542356272266324285408709304601235162067123614082180044973535616695001635693346506195672000⟩, ⟨3, 49, 20767314449343186862709093766729792190417275795601726018330058095152312724105720169268676990715851200⟩, ⟨4, 15, 36293687269174400641899811136340345498725077147997244444411998274356294483365776790929706461247840000⟩, ⟨4, 36, 36293687269174400641899811136340345498725077147997244444411998274356294483365776790929706461247840000⟩, ⟨4, 46, 136581485979176309695119612244011730004767389704525282384971065307248395661997868584400562426961747200⟩, ⟨4, 49, 18146843634587200320949905568170172749362538573998622222205999137178147241682888395464853230623920000⟩, ⟨5, 17, 17893079925813797821491954172397974156589762632169064024128872992302114800375652833395475504360668000⟩, ⟨5, 19, 16299231530662495449562868811733491854518167207089488306437041563735614105180900766491113133554347500⟩, ⟨5, 20, 79051272923713102930379913736907435494413110954384018286219651584117728410127368717481898697738585375⟩, ⟨5, 22, 21787795453186291789600067472592401026521873441079622382959245347041762741450327492682588676683144800⟩, ⟨5, 42, 51329643423546652336401161464252774348196894823596102857096968988018187912188741461457727709479088000⟩, ⟨6, 46, 69123283755315147988332047362176830883398978252221889442317386676243823684722570982948185363415612000⟩, ⟨12, 41, 241724123292337072515197169625532377599246226948019947379783901206824651425474830727369804215864395164⟩, ⟨13, 46, 96621647246214708274685544859147525692502248690256355491592895103391271270409745179150949625596604000⟩, ⟨14, 14, 7302055725736797961404165227656604350824138908776090761283794620553555119121043543388018683832347680⟩, ⟨14, 20, 24287953594188920257889390778686130351453680919748799742467557214287576039994887322427959141502444000⟩, ⟨14, 23, 25440478864642440449947079152300107565933251193163453076900333405774748729205433923642073086778534000⟩, ⟨14, 35, 14605220007071855646197036112703167196312134526055107906469408551054059312952747636881303500757732000⟩, ⟨14, 38, 21664874181236016518572704609559439666710748626179314217187966106719947436844119721214703832244876000⟩, ⟨14, 42, 58147792114957431562060016438332754235515391873830155962825046655220139786835621852799850473673236000⟩, ⟨14, 49, 18146843634587200320949905568170172749362538573998622222205999137178147241682888395464853230623920000⟩, ⟨15, 15, 68481875755672390122079767399089716271480510668114602574196203674608423971954781306251770384676308000⟩, ⟨15, 17, 64317128730863969959282119991839390214243692229868530694806549509911007361269729671116593859536108000⟩, ⟨15, 36, 49579039189139085032062073041348033295645749161589852790944412786612060727448887638147686307622636000⟩, ⟨15, 45, 25440478864642440449947079152300107565933251193163453076900333405774748729205433923642073086778534000⟩, ⟨15, 47, 97714566548285737182751281289516322241879987537377808409003553308543921255357234843079780719672096500⟩, ⟨15, 49, 20767314449343186862709093766729792190417275795601726018330058095152312724105720169268676990715851200⟩, ⟨16, 16, 108611964126249855609153027965234482603694189997457153003705183429019473662102793244491351598194344000⟩, ⟨16, 22, 407561610902251621753697651874221925248183195882396329090544735167260116005250688918144726420512676000⟩, ⟨16, 25, 128211047670268510461407306388684242534923521431625508017506526062582874652911966557914236173016048000⟩, ⟨16, 41, 89961954000215974884324140882085125568155610401355275007438371963210824077678162666660122775034401600⟩, ⟨16, 49, 342814700504146002653275953779288201138613359854640201704611560093747700908617922481932430636750499200⟩, ⟨17, 17, 56361961406247304526244412588199124774490708041595720784263338496647422021226853369443779445702528000⟩, ⟨17, 36, 149760545709929761468376995272137500239677743544746170590030050092500606453635922321359657198271158800⟩, ⟨18, 41, 21787795453186291789600067472592401026521873441079622382959245347041762741450327492682588676683144800⟩, ⟨19, 19, 90432178390069220036065253806124581221941227436854454797762820363324496156615542150256892922124714000⟩, ⟨19, 38, 213327073034614306935263046965046347003134529376809353130699340223501767354426298283273006574787958400⟩, ⟨19, 41, 152262596971641751213136180756068207315391237335465569685962533567596552932344629940602183317580344000⟩, ⟨20, 28, 29210440014143711292394072225406334392624269052110215812938817102108118625905495273762607001515464000⟩, ⟨20, 47, 21558450237889593981288487814986165226242695825910363199980726974967638923119271413812245637981216960⟩, ⟨21, 21, 23619815997687802170734399000482850347477057179782270438225896088111954995449400951387918527668664000⟩, ⟨21, 38, 21784362141580053798457678555562367556457813895942358023932620820513706995666928449585727253948086000⟩, ⟨21, 49, 76455099355037526816303306173987713805851942289787189982418515103869472538207573753011904407901864000⟩, ⟨22, 22, 221884938916017422170821793267329019482294582198060917306027812575905813567047139074814726388370848000⟩, ⟨22, 39, 150020143407994597292471435825934654924884738994737063505020522763950064671190806230136760882858984000⟩, ⟨22, 44, 72385641518064909368762905515609986360749494284683940824884986196131282601519686462372605449459066000⟩, ⟨22, 49, 391155214543527102918075214521908073612509518962540301999650311401874963794474659364244911386098595600⟩, ⟨24, 41, 14407875158985619739970028985263031215558237309395539762363357136735798290203473469626995847165664800⟩, ⟨24, 47, 5722035578812960990989108242096934653072505211629393670368999829048539147946217134606384711799868000⟩, ⟨25, 25, 18893475761988112806479763306491565465803100585438048929872408326770532266571317198451691287898668000⟩, ⟨25, 28, 14605220007071855646197036112703167196312134526055107906469408551054059312952747636881303500757732000⟩, ⟨25, 47, 25559638016233271552757135729125869193876732463389043021054433328050040292339885604783253756974218000⟩, ⟨26, 41, 21787795453186291789600067472592401026521873441079622382959245347041762741450327492682588676683144800⟩, ⟨28, 28, 38227549677518763408151653086993856902925971144893594991209257551934736269103786876505952203950932000⟩, ⟨28, 37, 63344051993799105821514979137658553204597562436688816175242175872663879305977938915085781506020508000⟩, ⟨28, 41, 21787795453186291789600067472592401026521873441079622382959245347041762741450327492682588676683144800⟩, ⟨28, 42, 43820411849692620509532739336324201994713444225785721659252860416485659868619094273097346636936378500⟩, ⟨28, 47, 43820411849692620509532739336324201994713444225785721659252860416485659868619094273097346636936378500⟩, ⟨30, 46, 19996795715356955548014940111073739829995433407425690247331946399042421262610631611751641271979044000⟩, ⟨30, 49, 108111163175215567450544339782253106681897542677272383502861929652574402291973861084058450758515274400⟩, ⟨33, 46, 137190137877479234426381286095366505985180791619429583999877353477066793147122636269714290423516835200⟩, ⟨34, 36, 1936387745918227004307349204938877116129583457417098491016232961823440621837060306629842422573163200⟩, ⟨34, 46, 107165552054625597988381727219844019002543633320659072883625125369751926042249866620985290816708956400⟩, ⟨36, 36, 16323481184374426898690805067138833925290032705591002954289338968825125114476600300043809794964524000⟩, ⟨36, 38, 8896196796928305631893461271658665155258333903401800495177741530247994053556783251917020208245344000⟩, ⟨37, 42, 42722538581183646609260722804088437186151683801346756341425221139417577134230263472493779465511558000⟩, ⟨38, 42, 27278713874630237783072089643195684527070895791987806196294631525074082993210734534348316949899546000⟩, ⟨38, 44, 60530547146358790207615202145503668227235995577191216472027104609284138473859629445507098317301323000⟩, ⟨38, 49, 144403692391817984042460101061138725128418598563269685845608387721366458280704186060041428833568368000⟩, ⟨41, 41, 72441029025166646442501639163259963797858520920397725806386851394380507134137336739960502815797100000⟩, ⟨41, 44, 284126314276534051112090124735551362356731181401264297608441646273350676024805615100514650391872017000⟩, ⟨41, 48, 21787795453186291789600067472592401026521873441079622382959245347041762741450327492682588676683144800⟩, ⟨43, 44, 151582853235161207680934679949121474247018955025932241249864486542741211178182377128367352142055431750⟩, ⟨47, 47, 69234153431957688181015400591605767772024467820364308695590279316842713932942324204436559608141260000⟩, ⟨49, 49, 236824914362485792681699141697819570583329930437424168977659724672326275841431406205471718415125592000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6624, 4⟩, 173074882191508008018794902176649495478286431278435310197028371489176819523633587406661690333088643200, leaf54_low0, leaf54_high0⟩, ⟨⟨3384, 6⟩, 23035657479427483392489395053326465557213192622665415223860003382343304819479547134840086078575588000, leaf54_low1, leaf54_high1⟩, ⟨⟨2424, 10⟩, 115921834379713598921732790625274771118763099063903489273639383873778505382694406345219477243334756000, leaf54_low2, leaf54_high2⟩, ⟨⟨7104, 0⟩, 12720239432321220224973539576150053782966625596581726538450166702887374364602716961821036543389267000, leaf54_low3, leaf54_high3⟩, ⟨⟨4803, 2⟩, 29210440014143711292394072225406334392624269052110215812938817102108118625905495273762607001515464000, leaf54_low4, leaf54_high4⟩, ⟨⟨11576, 2⟩, 144298551363448655366747887548820442303798364509811927597125003207735340618132423078720408446441784000, leaf54_low5, leaf54_high5⟩, ⟨⟨4801, 8⟩, 147163179815381093666596946964001305179138969733607975744549288747562783429094317275136783167070364000, leaf54_low6, leaf54_high6⟩, ⟨⟨5056, 0⟩, 5345070306914775367261608549170123609812238634523230545449767018587017914822959854664193133383772800, leaf54_low7, leaf54_high7⟩, ⟨⟨4803, 8⟩, 30924006488776056940372830882152286185184194832248471803251042791961777143818627028009368743005844000, leaf54_low8, leaf54_high8⟩, ⟨⟨13831, 7⟩, 38976202801783286163682530458664723290057751007186309828892060821772753107505681210819184376599012000, leaf54_low9, leaf54_high9⟩, ⟨⟨13831, 3⟩, 49542399571751852463963795118004418695404523833916572813326183159744574126945400881323405714023688000, leaf54_low10, leaf54_high10⟩, ⟨⟨9246, 0⟩, 38227549677518763408151653086993856902925971144893594991209257551934736269103786876505952203950932000, leaf54_low11, leaf54_high11⟩] }

def tree54 : ProofTree 36 := .leaf leaf54_data

theorem checked54 : CheckTree geSystem53 graph tree54 := by decide +kernel

def normal55 : IVec := tab [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta55 : ℤ := 20

def geSystem55 : LinearSystem 37 := leSystem53.append normal55 beta55

def leSystem55 : LinearSystem 37 := leSystem53.append (fun i => -normal55 i) (-beta55)

def leaf56_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf56_high0 : Dual 37 := { den := 3, massCoeff := 3, terms := 7, row := tab [8, 12, 14, 24, 31, 32, 36], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf56_low1 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf56_high1 : Dual 37 := { den := 2, massCoeff := 2, terms := 4, row := tab [7, 24, 32, 36], coeff := tab [1, 1, 1, 1] }

def leaf56_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf56_high2 : Dual 37 := { den := 9, massCoeff := 11, terms := 11, row := tab [3, 8, 12, 14, 18, 22, 24, 27, 28, 32, 36], coeff := tab [2, 9, 1, 3, 1, 8, 3, 9, 1, 3, 6] }

def leaf56_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf56_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf56_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf56_high4 : Dual 37 := { den := 5, massCoeff := 5, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf56_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf56_high5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf56_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf56_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf56_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf56_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf56_low8 : Dual 37 := { den := 5, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf56_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf56_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf56_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf56_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [26, 32, 33], coeff := tab [1, 1, 1] }

def leaf56_high10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf56_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 32, 34], coeff := tab [1, 1, 1] }

def leaf56_high11 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 24, 36], coeff := tab [1, 1, 1] }

def leaf56_low12 : Dual 37 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 36], coeff := tab [1, 1, 1] }

def leaf56_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf56_data : Leaf 37 := {
  den := 4771550264700399076516779809472131223092450772050981896356665303346133359513695642592770209746525955879291378198903502085
  productCount := 79
  products := tab [⟨0, 36, 785278139592623543832581128774703014036154467764344612209642317600376566328131978287066227644524311311043625044420951680⟩, ⟨0, 50, 487643244795825391379217193591227152905055094663757339232176935927646766803186519316072482078269003562411063155029181216⟩, ⟨1, 47, 211688043787878612306777067484291511801052126522378350377084106040121021096197752834792301276080005027544164622235534560⟩, ⟨3, 50, 289037179716586797190944902120873747979426464777738751003241037843670430214204634718596758327065673105758870203721674720⟩, ⟨4, 17, 571444662628550777355080350483570548121305950864746865882790562995503905467645010080002522298918026195086044003704275200⟩, ⟨5, 27, 653970554261963313475649060997568426771311810266280106158757017397646474556754149860591719047162786830873850866168166720⟩, ⟨6, 47, 347872379224747260491076933708415172085380428956781974013196061444869053225107726756536900000141120516693022108675034560⟩, ⟨7, 47, 187733623591412419314685413503127111218868381234910281840838080039834397796255836098413943391316676146713513472692355328⟩, ⟨10, 41, 611583573893132357972597732969948250962060118860132321500319062566317536391038603110368181701513346943687582754472081840⟩, ⟨10, 45, 887464603471079039373065003244955758247810775624369558983913508400867719856092655147192322976061219666982057952129622560⟩, ⟨10, 47, 633193185414953420595344957076108029150527636550605768926049448475586791935238878467794264044962248930858374824957628160⟩, ⟨11, 28, 69224747213759156344879681835781758627337477363822703234920431931786949791883628682230357364501054157725967403143036032⟩, ⟨11, 41, 34612373606879578172439840917890879313668738681911351617460215965893474895941814341115178682250527078862983701571518016⟩, ⟨12, 22, 173817216123854722348252113657664202563102285994523767607238939167316317191891787143605937599382997744533516439904643520⟩, ⟨12, 25, 401646711527643012703276172267492767408493660750895313983274511869735489112359918701011873838044235583246503992502584000⟩, ⟨12, 36, 248276445291624012535410519754813090175630813123675386282734371434794542343015848281913290989058368454190229199658182656⟩, ⟨12, 41, 1126685899404566462032382943299544393515862459530402523964061030309702402515874455292953509909037266783631303106798974080⟩, ⟨13, 36, 70452607063667636107468631130088529993210673271042952525280957330385280157319723725970780769336403632239802874819110976⟩, ⟨13, 47, 91668044212355491230923657840463566693068947527494530103442591323798477858889667188263296423380530693478666209492096320⟩, ⟨14, 15, 358498379089244791910009932046756401538324056053084845966785592880301047996289253149131741105728626274874879563593734976⟩, ⟨14, 27, 716996758178489583820019864093512803076648112106169691933571185760602095992578506298263482211457252549749759127187469952⟩, ⟨14, 46, 805724442625058601536072173998709833146038730501072362761710948416577271974610436909950924807213475750286342088117683640⟩, ⟨15, 27, 668959534958811687663866241617568676705423658580768291627082753263520891745694399532866041438207652132867430264139243520⟩, ⟨15, 38, 159643369503849780365183228025428723759539562109612367922274017877740217456853243522350147028861299883125339059027421120⟩, ⟨16, 22, 858044211626685783453998938544080601532145141572570568135848022989082289635299426319687997846642922227577663002930520240⟩, ⟨16, 28, 145551654453333125717563900942134912157422822100231612192029081728496717566394196532976769771229717414809382958768443040⟩, ⟨16, 36, 1031945158117808511924060279747265345977394069800693174569884585139598967383684733976814078711032225280669767757879853320⟩, ⟨16, 50, 442885399301287862140169456164835781715230932526556300254352818657509877674040011127197534961835473561583813551600197376⟩, ⟨17, 17, 370163755691002259656524152643209806171458068384278907650217840248575351304785351641089837903619004109686182914408013760⟩, ⟨17, 22, 357587854459833179647019835244051640416892154733162441601596342933017900564296830663645606459650811708025739947985438720⟩, ⟨17, 36, 206371660271686981258443500099276362430964423015440365522939632547065663370392637650779416801398246550532056913788614720⟩, ⟨17, 42, 15293470938937176252932438867108378451323412467053321570901606413501466700816781519769298273063992047208232267406829160⟩, ⟨17, 49, 634470116767273454165371999339272181434138510655020859925054622356847733292901668295565642016949877718059559421599163840⟩, ⟨19, 19, 84903255034669021190656955988217332327631756044851180251268704644349779549018431212954111409180881116173816146457841600⟩, ⟨19, 38, 980862241239779081594566434666969508834801118597905149777639968677985876687933795895435550446774982984471106906203682880⟩, ⟨19, 42, 169785674914728307652187370392143077579845688345887673096340778931731620501828514344628970275684662629619736877910417472⟩, ⟨19, 47, 166717259103016350284979164903128443647679802411925847678937029914893097239747276133581458764678313304988054886140952096⟩, ⟨20, 38, 93691277785803065740264927028792983275428703584977431446982071268126797404162274443691858144100304715575818434828933760⟩, ⟨20, 47, 392052265031832382019061639254609974247152489536164508086118936355732990053804146695168063144357888312400214758854025280⟩, ⟨21, 21, 728482890526473128383957393364551767452351861026051348110122320765260703916768829643972681098620689882285262203195526400⟩, ⟨21, 46, 615176708710702679820436086396610740481663745121007659090018997816482138233185446388604368220306298282412463569607594112⟩, ⟨22, 25, 1704473540124856955382322914222387672241945772110096125996912840724934403806066483648314284221364070262416586751311268480⟩, ⟨22, 28, 1218478787780490038538028837215989294385317847221817244668360878705939124273451438755878718385078018061534337954783120000⟩, ⟨22, 42, 292136506098881570872342097543131474090586001411467530415589869449742302693153214336817615991589725636467457189648818240⟩, ⟨23, 50, 545518772363130998961329599416045314136352345134486642662203755253233214532173706077096474434849892879288724930598444480⟩, ⟨25, 25, 809933191570576950487403552106049621894441386447045281127600941869273247565027484766527560203005217201227119932925505920⟩, ⟨25, 36, 396736693301327556547982189397526114251859491055423694864018302106653778863435788458914110706181402680835580438077383872⟩, ⟨25, 46, 1634096894845342120176342783060895231785241332096108332233322329113855346114669806221925020957522437920879612133880376000⟩, ⟨25, 50, 219281384786231571273663645521039249853534222873191007818074503722998971077887676202574497297608709500412153834142035750⟩, ⟨26, 36, 785278139592623543832581128774703014036154467764344612209642317600376566328131978287066227644524311311043625044420951680⟩, ⟨26, 50, 207249703148263794554890504890026267982782728947461982015369648124783512381977718049722126900430825560955196060131333344⟩, ⟨27, 41, 716996758178489583820019864093512803076648112106169691933571185760602095992578506298263482211457252549749759127187469952⟩, ⟨27, 46, 564492936263984702050202698898446754622955242310700280125957508155491636974790846452913205900415563599632430298748497745⟩, ⟨28, 28, 439200679055477634391032494374503341161187818031104025840710678729555757344365571099556484041901371610280052115801575604⟩, ⟨28, 36, 708773273859709133929006821979091746157885046748953937630750311025723146410267391812756444103379493498202212668785461760⟩, ⟨28, 40, 74711319409421696099920473797564938572227108920469253603151897719401737118812669637286342294300086410161301682112693600⟩, ⟨28, 49, 634470116767273454165371999339272181434138510655020859925054622356847733292901668295565642016949877718059559421599163840⟩, ⟨28, 50, 547953873397529558916042748677614827926685193026861692381816093205698892280484196403441443003195227252412029288308098440⟩, ⟨29, 47, 76865326057409153509162294975206422550889418793517066036650453052245289886633043177427848569451736980764052139531721280⟩, ⟨32, 50, 265086829608244388384162273696545226489605816095590907228961177834025422814157546342667836733109195484942692635051705440⟩, ⟨35, 47, 66118654960024004493047403139092111918885515331001889100988007404329666660344145508101908469228159612872542273869709440⟩, ⟨36, 36, 369888599453364262861621777250993339287822068970591963575294666745151752763940762338606283813640737885966547862862844800⟩, ⟨36, 41, 358498379089244791910009932046756401538324056053084845966785592880301047996289253149131741105728626274874879563593734976⟩, ⟨36, 42, 215438460183288917650004790997526722531686332144577225607483499042368487437592922278489245237944931447629011071296202080⟩, ⟨36, 50, 244556186768425916390855856143737623526857301864952887079109970439135071161124843436857571473597321574947131018669568800⟩, ⟨38, 42, 554549459640235387194454411641048634725382281947098219720355567422903758070996246372017773395699696301834138615855291840⟩, ⟨40, 41, 34612373606879578172439840917890879313668738681911351617460215965893474895941814341115178682250527078862983701571518016⟩, ⟨40, 47, 51752309467986973871094587055724664607515235246427725923224524956751167143761776943254024524902012133719831533958033600⟩, ⟨40, 50, 332899739508027836575459599525894005359039862073532767217765200070636577487546686104745655432276664097369893076576560320⟩, ⟨41, 46, 1755207073427885187393772002949877112724093005755547423886582185658533453510634434911942352211049986453435267311105297600⟩, ⟨41, 50, 69224747213759156344879681835781758627337477363822703234920431931786949791883628682230357364501054157725967403143036032⟩, ⟨42, 42, 532589028962349773473419420046361935680711457394786287416728380067449710528671881262489822320278611429884863107324838720⟩, ⟨42, 47, 403982165249624834694074774930517805225373719736731190888864159191150564480361500336909131379211138167149087498145889760⟩, ⟨42, 49, 63020642510639231955480087708989997240925156279329159077073789447334345801101605356936127223342940813401470324559462048⟩, ⟨45, 46, 1212318921074837528636364274494949504858001842990910859118767080387529946681033208681125872225685050361105994982451447680⟩, ⟨46, 46, 325183009338625244165272775243884408572784881496955744333718718845077083340871983135233702362451057604616766208783872320⟩, ⟨46, 47, 599752827061905972980063998160020993018997262293906230033731019720604653464933154756793774789881063352254816608693692160⟩, ⟨46, 50, 519032803584003845736110063702506351989537222120415323919251552149686365559487705076373119141217510071877904986306429440⟩, ⟨50, 50, 379556142393622647004595982792780665201026509409596071714194413716900037211180123172456220776951802626167946272914941880⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 1⟩, 364201153067964082271160999923793331084170822556110516347754184590552627361928841324771519051461969902985425058334312120, leaf56_low0, leaf56_high0⟩, ⟨⟨11576, 6⟩, 245721204930276834262684550707935335692161558871841152329599942088066679351087354334401084588534751263886998921592838336, leaf56_low1, leaf56_high1⟩, ⟨⟨4803, 8⟩, 889060443916881179503805779474567067303601044751366427321746719504885264207482232349255206274120071011038569145250335168, leaf56_low2, leaf56_high2⟩, ⟨⟨12935, 10⟩, 606159460537418764318182137247474752429000921495455429559383540193764973340516604340562936112842525180552997491225723840, leaf56_low3, leaf56_high3⟩, ⟨⟨12935, 6⟩, 207889671352523607487994480201854970151599581917289134714828475562783422870853843397361913454596008077403190489729345760, leaf56_low4, leaf56_high4⟩, ⟨⟨11326, 0⟩, 25146576721730692969248595133269112394270907455708228353735447699670395840078186214324221666381899966951085467356683520, leaf56_low5, leaf56_high5⟩, ⟨⟨6640, 3⟩, 648237541310916949746144719711719839567019264569890369778384056720179815453107949459801180582645175513599357620168456160, leaf56_low6, leaf56_high6⟩, ⟨⟨13831, 3⟩, 443732301735539519686532501622477879123905387812184779491956754200433859928046327573596161488030609833491028976064811280, leaf56_low7, leaf56_high7⟩, ⟨⟨3384, 6⟩, 44733402496391240539827383686292006970120981466130965594887198759491790099889085945325197448712176738084079382164975293, leaf56_low8, leaf56_high8⟩, ⟨⟨4801, 8⟩, 375791484874692563015061129965672403976974877117894674703853773343986298870225412846393368550148579713369537331347909888, leaf56_low9, leaf56_high9⟩, ⟨⟨9246, 0⟩, 762360982154380437920786225067382562914472646574481125497269236110406922101771203176631039734590781879664006208650839040, leaf56_low10, leaf56_high10⟩, ⟨⟨12931, 6⟩, 126999773880755866678343902987698473527339668547697544908171514855844879371041257943635541552744329395828058068503858880, leaf56_low11, leaf56_high11⟩, ⟨⟨3388, 6⟩, 31516267720927338117007403741993487957813108914931547755094459716066430717667343686710839241717077402437044038513412800, leaf56_low12, leaf56_high12⟩] }

def tree56 : ProofTree 37 := .leaf leaf56_data

theorem checked56 : CheckTree geSystem55 graph tree56 := by decide +kernel

def normal57 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1]

def beta57 : ℤ := 20

def geSystem57 : LinearSystem 38 := leSystem55.append normal57 beta57

def leSystem57 : LinearSystem 38 := leSystem55.append (fun i => -normal57 i) (-beta57)

def leaf58_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf58_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf58_low1 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf58_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf58_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf58_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf58_low3 : Dual 38 := { den := 5, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf58_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf58_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf58_high4 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf58_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf58_high5 : Dual 38 := { den := 4, massCoeff := 5, terms := 7, row := tab [3, 11, 14, 24, 28, 33, 36], coeff := tab [1, 3, 1, 1, 2, 2, 1] }

def leaf58_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf58_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf58_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf58_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf58_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf58_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf58_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf58_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf58_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf58_low13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf58_high13 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf58_data : Leaf 38 := {
  den := 202775425300795169890974455179505374874347937613011904741973565825612415964726786829636110015503039088270281482562463788833022720
  productCount := 74
  products := tab [⟨1, 25, 18254380912529420470870376734384532962247058288035608209110412656657145170693460945505966742216843371142626872072492576940416000⟩, ⟨1, 42, 22120065242169890346324453804450425394208951800587342201828095951529904027792527443189939585428895866448743686246119675324096000⟩, ⟨5, 33, 23593269365243063158091551576797348099629687717906925763386879338326762399588925298953422422165496939815680233685339129040624000⟩, ⟨5, 38, 22359183791218455837875313787007256761112492232929778446819748030906155995626724218457525475847856435658894786670479833060928000⟩, ⟨5, 46, 27247169816945202046376102190080480603118436575651955516871314262629792616343904321949537922486394569805950583959374860416144000⟩, ⟨5, 51, 4821437614268633943090758730119757772944462755162668525640440961175561700576738425355977444180638368024044672332269992416256000⟩, ⟨9, 47, 17243769138462149908757360070130251979530346346387002335579571542984408401854744474603783470072112130000967533047875973339008000⟩, ⟨10, 41, 43748197048281771847544983347910431707119504913770630580113520372740252943036235354737656121595995108355297483055046397533664000⟩, ⟨10, 45, 47490251938181546481288868449205345264927654533561739248564818258855443134782523601862152452545334287153418406014505354321651200⟩, ⟨10, 46, 23641211700792804022744618320379173932488127198089141605841765418741722351871140423275943122760382601778011881303394444029112000⟩, ⟨11, 38, 34665186470398287966857309649238081874296386483846435405914457527346632234488242602621779742125519883609928657119764375489728000⟩, ⟨12, 22, 23244715375186104071356474579585879537190824020088126902529605161348583751005191264353771239142058128730540121375998924193696000⟩, ⟨12, 25, 12168103179010464913875302345139738679468587878341784691585062875766823841830543600992148074750886081300682741798566393360526080⟩, ⟨12, 36, 28910032375663161320200186422849733741999836448542538097028340875048836787327887278952975922280474022948430627677444977133164800⟩, ⟨12, 41, 26945683030442754471285634563829258148007362434556399666680209165451008507550154827371889676021775704512001409577244927022144000⟩, ⟨12, 44, 10716075014540259721598681061329580519126893772207648341334269375400109063699289829143239167548116319947761111227271152232960000⟩, ⟨13, 47, 22732182681190834956652013197259377465841820343669580972944386984534998361102400933843433640907406826947119311924273908671008000⟩, ⟨14, 20, 9096647055548720472114342122575882038301055142120067711387250170977836645167952560108466018943054678193122542241672325731264000⟩, ⟨14, 27, 12168103179010464913875302345139738679468587878341784691585062875766823841830543600992148074750886081300682741798566393360526080⟩, ⟨14, 38, 10444723758807266020493821755484754231303508908447883855437822210958647074532655451495406072747541700687281323432245831210752000⟩, ⟨15, 15, 22274247451117482844437007430956634611997938061818120512838765724468558287869718934870563944366161759703132634045492874875440000⟩, ⟨15, 20, 9153537998252606504921240480295691082849990881400540139106115503335123251126286560425387217716313501479951912085180336028480000⟩, ⟨15, 25, 32035985933750079329113089965454898080102738232813764641306827626217599400423821293820902669330400626135039269845126722446440000⟩, ⟨15, 47, 48927687607909212066281810129058389795066000210115567815814064010950515447920017976017378622250066410824423612127102630645472000⟩, ⟨16, 17, 5958016622490999769505797758448836264899873537417823012828844345949857248353938486361503765414746480486210005400427989216076800⟩, ⟨16, 22, 60867810877508606455679507020326642564412182522885105119413840764827315314674993786927972648484692600494666922859585143997248000⟩, ⟨17, 17, 21696129917529920548388771073353513035839261419716020001887781028488143111372027817084348106256272104421262396224921309482920000⟩, ⟨17, 19, 10196734507550668922241873473580786602906637886878590523674633694776668023880343799714090565433703420084371012680362899464128000⟩, ⟨17, 44, 24448428653479524365823235937204349784176016488104376356610304197028203371266902492112023470349277040821529883060360671771808000⟩, ⟨17, 47, 17298876267800721444408324568105496610254798254145912900922503180914722340170464284532091939301017719937449753918107092799296000⟩, ⟨17, 49, 9902427717293672618713624955354605045140452374952624260730031637180032423364700196119912170207426823975164991698052077930115625⟩, ⟨19, 19, 20701213597509153111840912294211204789176663345506496447621646760964319684775146264663689054506986124473479866381644094817504000⟩, ⟨19, 38, 23101405564989625928560301831330485060147016637308831823741802838737417576055971554302969295141971222899481683858165363738902000⟩, ⟨19, 47, 6349955996874345682387633317750679023858362884979404927115492694464095938332964697190944853098962077652019695654829168094208000⟩, ⟨20, 46, 16657225433279212750000413887939409554371783543246796292382016257038773226325179467477273202944402575360277538396394788994560000⟩, ⟨20, 47, 31216825211544894064259002831657149832323871945498209134462740923322531087498740660719417389222903074815976602278700053738080000⟩, ⟨21, 51, 75776093804307046846335366589769130765643733177399200696693983612627332589016923146972763281390897076691977363186018153598944000⟩, ⟨22, 22, 50183831645603567087792367750455011535896650638478976166168381583705969265191470455329092011345236143161476615860171927978880000⟩, ⟨22, 28, 1972139899353397879072172179115030580140775993248263321164515863171284253132989238410396770624130645267533669659411084823424000⟩, ⟨22, 39, 38698176059502435044127575607450627555459641028681429076537861369607545934085659945766515876180484189693706472004049027186752000⟩, ⟨22, 41, 9726204921998160730478557996965437379847340651055508171845203319065318376973393694670594549545776289475035524907017355237155200⟩, ⟨22, 47, 202801719650174415231255039085662311324476464639029744859751047929447064030509060016535801245848101355011379029976106556008768⟩, ⟨22, 50, 1972139899353397879072172179115030580140775993248263321164515863171284253132989238410396770624130645267533669659411084823424000⟩, ⟨25, 25, 43001732620762016909500042487383937421742615621134898020877445183398488269122988102001435284687353912485312927012717532395840000⟩, ⟨25, 36, 9603424050286810749112355611298772402551810303240962848511888063511420859383437382398631256767180287006109870500261313237184000⟩, ⟨25, 51, 7930793505872742495077012701673945135594051689794459296191381762604075129684711844222070439781769326732288565418060032916544000⟩, ⟨26, 47, 6349955996874345682387633317750679023858362884979404927115492694464095938332964697190944853098962077652019695654829168094208000⟩, ⟨27, 38, 445718065165218495013747338649807277636212010195669768922529775669114426440679252783595167573292530450574459406540893529689600⟩, ⟨27, 47, 7347888393122261421422284024842837366828857414457599451440255359762574783714096377410717436443771788225049964854206759275680000⟩, ⟨27, 49, 7930793505872742495077012701673945135594051689794459296191381762604075129684711844222070439781769326732288565418060032916544000⟩, ⟨28, 28, 6084051589505232456937651172569869339734293939170892345792531437883411920915271800496074037375443040650341370899283196680263040⟩, ⟨28, 44, 69597214619750432231260519742477642704883624995672655057354790006730075419752757586546744731345902574715578738838495076886272000⟩, ⟨28, 46, 3866237289691366668186837833522158448126934334539561860411198487389805380131021941389763975224140580424826983240445705573824000⟩, ⟨28, 47, 22120065242169890346324453804450425394208951800587342201828095951529904027792527443189939585428895866448743686246119675324096000⟩, ⟨28, 49, 12168103179010464913875302345139738679468587878341784691585062875766823841830543600992148074750886081300682741798566393360526080⟩, ⟨30, 41, 2417904258124285129433741151542918763928184377216450013231011003629771255207261520316373189220245619731879332697181598283264000⟩, ⟨33, 46, 10225296789084424297374203651377931663418981410371247639987447794762036841874406387388359726681416875042590539326526380975232000⟩, ⟨34, 36, 4863350591131280940797482951694539839915502749137403953471248151785301295695660911667525209732568377818018681774007351463040000⟩, ⟨36, 36, 20561540412771152024513584539101301575053643693391489606911792479506372553786937781825935024925901418064120606027460109734080000⟩, ⟨36, 38, 5592500251601326399700792079285317728831716731700384836480798128678511199680220813228128045966783636785509726516031965985728000⟩, ⟨36, 42, 30037026914479356699215506299715051217619088225392556695264455515597369034140769869660563003726225430517517833857543871931840000⟩, ⟨38, 42, 47328289299924017556885656729442779772339898398840080480688692632309699890433852979354912776160583746793787404895240736524800000⟩, ⟨38, 44, 17959280350492284727563457139738488060069441691467211738261332582307982509513745096832189483624150664953323756060554395286880000⟩, ⟨38, 46, 60840515895052324569376511725698693397342939391708923457925314378834119209152718004960740373754430406503413708992831966802630400⟩, ⟨39, 41, 15166795272983129344217791384611497641787769791380429636947193755407365899717557907219557785480093050054269799250349849274160000⟩, ⟨40, 41, 17138173491564035089965214570619350252772658983579978438852201233474399777226117747876264894015332508874201044786713230085248000⟩, ⟨41, 41, 1169560090254754413098356626791593490913935782232005449018172133387814671456222952805858138672711080478727676066759553379520000⟩, ⟨41, 46, 35697241469035802681011728818649743574971622602278194886027607926356753617615115155971862974396732126264758043541712633583176000⟩, ⟨41, 51, 27336176496624892375641520245417615696962841431758617682708378580351735589365852559832590720926529790940473901505995929784592000⟩, ⟨44, 45, 33834256745657239124008378380120546411922706663395917232883089403304736310617591922356726640010839020032049164800033857585382400⟩, ⟨46, 47, 26944000712715936543179791669743984422706244412302884251829320721350025114373682944071185930646485589277905636248308344333312000⟩, ⟨48, 51, 445718065165218495013747338649807277636212010195669768922529775669114426440679252783595167573292530450574459406540893529689600⟩, ⟨50, 51, 15414857550607081442755727436439890646991085198216037614042834997012603441748907174653552588758050459288275840758278883117056000⟩, ⟨51, 51, 7930793505872742495077012701673945135594051689794459296191381762604075129684711844222070439781769326732288565418060032916544000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 7⟩, 22079219478043182303402766352068074216777679617958883512956767314899478745257034759864784813056043292682690458908689020210632000, leaf58_low0, leaf58_high0⟩, ⟨⟨13831, 3⟩, 14812874609242487168285560623786755807232676700061933555493104430437700559997341701074992122870711254350100725961070199974080000, leaf58_low1, leaf58_high1⟩, ⟨⟨2424, 10⟩, 7970373261360566537472905466248737126289468042581955038156154722118006883295115895846385201801890446266822756636615541502528000, leaf58_low2, leaf58_high2⟩, ⟨⟨3384, 6⟩, 6016367455629401687948233545186520978723652844668373147878893881714127981127586452900938479481278655772896287663073618472448000, leaf58_low3, leaf58_high3⟩, ⟨⟨9735, 3⟩, 3761920600593454582704562276462538658632784335631243159287118932923975892640134334202181810631246399502740589088932836620736000, leaf58_low4, leaf58_high4⟩, ⟨⟨6640, 3⟩, 34173770438289058920183860177418234781196310339726006730510535700818427916743239395051612917118050228330646742620283148940704000, leaf58_low5, leaf58_high5⟩, ⟨⟨11576, 2⟩, 3195405246588882592929438641055603644818431690741014887496077435863136513085751996058862414587942773450809543539539494054760000, leaf58_low6, leaf58_high6⟩, ⟨⟨11576, 6⟩, 7484349177565960562105840728161347203641393337868954869824145816443879743983072452991202188834870407149229464201499170519371200, leaf58_low7, leaf58_high7⟩, ⟨⟨4803, 2⟩, 40883105287568317128847169683051288224562894728292468459790662182063599114903683186357349853274418310294071104186164716861184000, leaf58_low8, leaf58_high8⟩, ⟨⟨9246, 0⟩, 17855079128201952457942296476661464991773880592398150992908436545693762536194621578328381975652855178430699599222600708610496000, leaf58_low9, leaf58_high9⟩, ⟨⟨11326, 8⟩, 21903616480641455266399845390446374158297966320606770410519490564171538046497166583742748546247888964645447544533632855477440000, leaf58_low10, leaf58_high10⟩, ⟨⟨11326, 0⟩, 12117802865230263818778485988207556370008176579333231654528529357678347681642593214065837053021363440603836627495753830291392000, leaf58_low11, leaf58_high11⟩, ⟨⟨4803, 8⟩, 3042025794752616228468825586284934669867146969585446172896265718941705960457635900248037018687721520325170685449641598340131520, leaf58_low12, leaf58_high12⟩, ⟨⟨4801, 8⟩, 7479515477087570635504664244465944042525475513557472149727383221844728388901809378902795620236758216465119353054967048957120000, leaf58_low13, leaf58_high13⟩] }

def tree58 : ProofTree 38 := .leaf leaf58_data

theorem checked58 : CheckTree geSystem57 graph tree58 := by decide +kernel

def leaf59_low0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf59_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf59_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf59_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf59_low2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf59_high2 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf59_low3 : Dual 38 := { den := 5, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf59_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf59_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf59_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf59_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf59_high5 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf59_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf59_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf59_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf59_high7 : Dual 38 := { den := 5, massCoeff := 5, terms := 9, row := tab [0, 1, 3, 8, 22, 24, 27, 28, 33], coeff := tab [1, 3, 1, 1, 2, 2, 1, 1, 2] }

def leaf59_low8 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf59_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf59_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf59_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf59_low10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf59_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf59_low11 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf59_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf59_data : Leaf 38 := {
  den := 44870
  productCount := 70
  products := tab [⟨1, 25, 510⟩, ⟨1, 42, 5148⟩, ⟨1, 47, 5148⟩, ⟨1, 51, 16356⟩, ⟨4, 15, 13152⟩, ⟨4, 17, 7010⟩, ⟨4, 20, 4778⟩, ⟨4, 25, 378⟩, ⟨4, 36, 7570⟩, ⟨4, 38, 2480⟩, ⟨4, 42, 3040⟩, ⟨5, 17, 2042⟩, ⟨5, 22, 3040⟩, ⟨5, 27, 3770⟩, ⟨5, 38, 2776⟩, ⟨9, 17, 998⟩, ⟨10, 17, 1586⟩, ⟨10, 27, 348⟩, ⟨10, 38, 4618⟩, ⟨10, 46, 4056⟩, ⟨11, 38, 6868⟩, ⟨12, 14, 998⟩, ⟨12, 22, 24048⟩, ⟨12, 27, 808⟩, ⟨12, 36, 12228⟩, ⟨12, 41, 11200⟩, ⟨12, 47, 1424⟩, ⟨12, 50, 734⟩, ⟨13, 22, 312⟩, ⟨13, 27, 312⟩, ⟨14, 26, 852⟩, ⟨14, 38, 4930⟩, ⟨15, 15, 4618⟩, ⟨15, 21, 1182⟩, ⟨15, 25, 5052⟩, ⟨15, 36, 4618⟩, ⟨15, 43, 852⟩, ⟨15, 47, 2188⟩, ⟨16, 44, 4202⟩, ⟨17, 17, 10158⟩, ⟨17, 22, 8612⟩, ⟨17, 25, 1310⟩, ⟨17, 43, 998⟩, ⟨18, 46, 3020⟩, ⟨19, 27, 1186⟩, ⟨19, 28, 734⟩, ⟨19, 38, 312⟩, ⟨20, 25, 312⟩, ⟨20, 47, 3466⟩, ⟨21, 27, 8196⟩, ⟨22, 22, 11820⟩, ⟨22, 44, 8072⟩, ⟨22, 46, 8976⟩, ⟨22, 48, 1182⟩, ⟨25, 25, 9350⟩, ⟨25, 34, 426⟩, ⟨27, 28, 6280⟩, ⟨27, 40, 730⟩, ⟨27, 41, 1186⟩, ⟨28, 28, 958⟩, ⟨28, 41, 734⟩, ⟨28, 44, 22686⟩, ⟨28, 46, 4638⟩, ⟨38, 46, 3466⟩, ⟨40, 44, 4130⟩, ⟨41, 44, 1214⟩, ⟨41, 46, 10304⟩, ⟨44, 49, 3778⟩, ⟨45, 46, 2776⟩, ⟨46, 47, 1872⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨6640, 3⟩, 4675, leaf59_low0, leaf59_high0⟩, ⟨⟨7136, 0⟩, 426, leaf59_low1, leaf59_high1⟩, ⟨⟨2544, 3⟩, 4653, leaf59_low2, leaf59_high2⟩, ⟨⟨3384, 6⟩, 1033, leaf59_low3, leaf59_high3⟩, ⟨⟨12935, 10⟩, 2898, leaf59_low4, leaf59_high4⟩, ⟨⟨13831, 3⟩, 426, leaf59_low5, leaf59_high5⟩, ⟨⟨11576, 2⟩, 6055, leaf59_low6, leaf59_high6⟩, ⟨⟨12935, 6⟩, 3157, leaf59_low7, leaf59_high7⟩, ⟨⟨4803, 2⟩, 5064, leaf59_low8, leaf59_high8⟩, ⟨⟨9246, 0⟩, 9136, leaf59_low9, leaf59_high9⟩, ⟨⟨4801, 8⟩, 6868, leaf59_low10, leaf59_high10⟩, ⟨⟨4803, 8⟩, 479, leaf59_low11, leaf59_high11⟩] }

def tree59 : ProofTree 38 := .leaf leaf59_data

theorem checked59 : CheckTree leSystem57 graph tree59 := by decide +kernel

def tree57 : ProofTree 37 := .split normal57 beta57 tree58 tree59

theorem checked57 : CheckTree leSystem55 graph tree57 := ⟨checked58, checked59⟩

def tree55 : ProofTree 36 := .split normal55 beta55 tree56 tree57

theorem checked55 : CheckTree leSystem53 graph tree55 := ⟨checked56, checked57⟩

def tree53 : ProofTree 35 := .split normal53 beta53 tree54 tree55

theorem checked53 : CheckTree geSystem52 graph tree53 := ⟨checked54, checked55⟩

def leaf60_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf60_high0 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf60_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf60_high1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf60_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf60_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [7], coeff := tab [1] }

def leaf60_low4 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf60_low5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf60_high5 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf60_low6 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf60_high6 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf60_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf60_low8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf60_high8 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf60_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf60_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf60_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf60_high10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_data : Leaf 35 := {
  den := 987365697437558936626417256060579855217112571826295808504439306464952739790815239259074320
  productCount := 65
  products := tab [⟨2, 17, 302076433420981851049599023706708112921646745742287898983928755218529958500740429298346800⟩, ⟨5, 41, 48202096856353848959375399624599398951986073093945738081505284093925770237500202165840840⟩, ⟨6, 41, 22187989491688796005221731614078012565792791891740154897974523667736762668222275009285200⟩, ⟨7, 47, 244229304967048036980757459823479076145826346199888490718908728440570728232290557526146550⟩, ⟨8, 41, 8187110550415849272241849559091803973281751568676922827196238003435206788854819551519000⟩, ⟨9, 14, 19280519131780963024064721561873545348795278051866701918024110751358101578604248222354200⟩, ⟨10, 41, 83554152378918902603770999648886138134755312294076187020339563326699119686628567088629200⟩, ⟨10, 47, 70697289333044822708385505282477939310059435815247301801737999866071444642497066792328025⟩, ⟨11, 25, 7880910748758335183154583121762030688990256185036554447798248714367162566877125046057400⟩, ⟨11, 40, 48202096856353848959375399624599398951986073093945738081505284093925770237500202165840840⟩, ⟨11, 44, 70697289333044822708385505282477939310059435815247301801737999866071444642497066792328025⟩, ⟨11, 47, 96405862067160707535563736235202695155770290521031928389858190549892725777860625161051950⟩, ⟨11, 48, 18594454470435996652210302388445792074911096783096739980411794787463012028924505422094000⟩, ⟨12, 22, 89978632962954260835270387924648076474281218637524625725382712929612934878726419007885000⟩, ⟨12, 46, 93192206759894817630056149927468641786194217318294521557741263983188278566470021260623800⟩, ⟨12, 48, 8722310356715118570957306155710879498036919074049795874203765929454822780352396094639500⟩, ⟨13, 48, 19280519131780963024064721561873545348795278051866701918024110751358101578604248222354200⟩, ⟨14, 19, 192814501080789727277356083181054079053065670561183613435150824611964095506746781715682200⟩, ⟨14, 21, 25706558239483232294807189645186241777409636996465812597771667065934071777739180158686640⟩, ⟨14, 35, 109261769573031984795256862125975025330332931036432102875761854873459053118997101454353160⟩, ⟨14, 48, 62895883255762931851000125965690301545197261949942896113722524876137526936664457015703800⟩, ⟨15, 15, 121081614896116673852352704850514906922581623534078102815591185455486569967612080457582000⟩, ⟨15, 21, 47065091300068069822435346522154323814762296391049223092407420132932494037106377466450300⟩, ⟨16, 16, 227360927996726759930263981734095613086342678860388171027515159550965302649453874243794344⟩, ⟨16, 17, 179957265925908521670540775849296152948562437275049251450765425859225869757452838015770000⟩, ⟨16, 22, 475607424636205662196597861469044080565040114068427839743825759328620572320148983022258100⟩, ⟨16, 27, 316534507006010298465944444539420016159355549119228925189608432414028675522754783807941000⟩, ⟨17, 17, 54631561170831590164004115155040936472724627269203660744068176021303270564334063096411400⟩, ⟨17, 27, 179957265925908521670540775849296152948562437275049251450765425859225869757452838015770000⟩, ⟨19, 25, 3212686114035199855419849425682662340057850019031790324164423980089867479617867368481100⟩, ⟨19, 38, 302076433420981851049599023706708112921646745742287898983928755218529958500740429298346800⟩, ⟨19, 44, 12853279119741616147403594822593120888704818498232906298885833532967035888869590079343320⟩, ⟨19, 47, 141397511981000876868037877170987971142962265586713728857165676225301658301223102614251400⟩, ⟨21, 21, 57615151202960780931179313384611040638520298853895058971342312887790140589851777040701100⟩, ⟨21, 27, 61058803661517659595063422820339870175398112830286444361017373200280125924843952872459800⟩, ⟨21, 41, 75951194798473186325566696678959350705983018398648991766143561785714302979683941377937800⟩, ⟨21, 45, 19280519131780963024064721561873545348795278051866701918024110751358101578604248222354200⟩, ⟨21, 48, 37186494076655053564595642399958019761241036280896973890696263367810769121221877791535780⟩, ⟨22, 22, 341439278412896674454605973243884626003094317741231919571450772518712652467052209517885050⟩, ⟨22, 41, 49963075132489590040673995646640729500562322946581143981101668355421698104707749388378360⟩, ⟨25, 25, 3212686114035199855419849425682662340057850019031790324164423980089867479617867368481100⟩, ⟨25, 28, 241018458160488244606464984127897672906986111718379467204562236066666721455530373972655952⟩, ⟨25, 40, 53176891845801459421539419363288861265761036171397620144854517058120203396256151095761400⟩, ⟨25, 46, 292432851666689656202154614644780101133528058817967648078823790350897802620138279207076360⟩, ⟨25, 47, 9639551920029372323049608644052023590299099964124209554698834201534172344701867036809400⟩, ⟨25, 48, 74828071770029959910401200240083796536578463597929598172559183792579895541906729675491400⟩, ⟨27, 27, 89174471368392348253848167265067616334881041188402896752632103554717881300412375132529800⟩, ⟨27, 48, 5280029584920595840814797095328724915389193792419448625453830498472117319443268651942200⟩, ⟨28, 41, 131754564610213131905605250348226912237549319697977913369242609592903107580512817920892100⟩, ⟨28, 48, 27773995284955032974187540276412702086576068612726776173273313733172600245735337212748000⟩, ⟨32, 48, 19280519131780963024064721561873545348795278051866701918024110751358101578604248222354200⟩, ⟨35, 41, 89978632962954260835270387924648076474281218637524625725382712929612934878726419007885000⟩, ⟨35, 47, 109261769573031984795256862125975025330332931036432102875761854873459053118997101454353160⟩, ⟨39, 48, 233442273035596717439739376523508354160246961254231159252272370844390885394734237190573600⟩, ⟨40, 46, 99619255501956529190749677508673375702483473685073454078964799430304711571054160657908200⟩, ⟨41, 46, 17521100261443188077192317292327783409209026165032804989893243376453925843956316330401100⟩, ⟨42, 42, 144608157203335502415784851059819364009230572845446939905286541407134315156997276140947600⟩, ⟨42, 47, 70697289333044822708385505282477939310059435815247301801737999866071444642497066792328025⟩, ⟨42, 48, 222884040570001466087350033547524114230970886053178229926600136058186684098505437566009400⟩, ⟨43, 44, 83554152378918902603770999648886138134755312294076187020339563326699119686628567088629200⟩, ⟨44, 44, 23533064502324852550616002390682741824962613990876734236349145050703188177124868882905080⟩, ⟨44, 45, 205659554772812126369936919824320668544613269233146612689314922610862389665918700718015600⟩, ⟨45, 46, 607363230188439091081315519280283586132060959021412531993690731382625620692672556078492872⟩, ⟨46, 47, 215309387060962052073896816262804765807799601834621722464796651926728159543697573170747544⟩, ⟨47, 48, 259380495443842391036369284884747971278923138304820141691924239305929978100430063951070600⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨4801, 1⟩, 217719646887196310801238241463140498301841770437700269936375013489666983681931073528611025, leaf60_low0, leaf60_high0⟩, ⟨⟨12935, 10⟩, 168712688445691011367686572783422319171432461741035661755756971535468583568403434001221925, leaf60_low1, leaf60_high1⟩, ⟨⟨13831, 7⟩, 144608157203335502415784851059819364009230572845446939905286541407134315156997276140947600, leaf60_low2, leaf60_high2⟩, ⟨⟨11580, 6⟩, 24106584717318040827646805049679875300373043479530503999020133547449504099350345584859200, leaf60_low3, leaf60_high3⟩, ⟨⟨7136, 0⟩, 9639551920029372323049608644052023590299099964124209554698834201534172344701867036809400, leaf60_low4, leaf60_high4⟩, ⟨⟨4801, 8⟩, 63391172312344352011027456955785139013359367496148672116100365770566996066701188426333300, leaf60_low5, leaf60_high5⟩, ⟨⟨5056, 0⟩, 78006151367695945695847180896463662142833208290387330287954805340522590397965433298336550, leaf60_low6, leaf60_high6⟩, ⟨⟨5088, 0⟩, 12853279119741616147403594822593120888704818498232906298885833532967035888869590079343320, leaf60_low7, leaf60_high7⟩, ⟨⟨11326, 8⟩, 126932133772790804544097767052507408029177099241577767061226226545988287171526586960389200, leaf60_low8, leaf60_high8⟩, ⟨⟨2544, 3⟩, 99619255501956529190749677508673375702483473685073454078964799430304711571054160657908200, leaf60_low9, leaf60_high9⟩, ⟨⟨9246, 0⟩, 41777076189459451301885499824443069067377656147038093510169781663349559843314283544314600, leaf60_low10, leaf60_high10⟩] }

def tree60 : ProofTree 35 := .leaf leaf60_data

theorem checked60 : CheckTree leSystem52 graph tree60 := by decide +kernel

def tree52 : ProofTree 34 := .split normal52 beta52 tree53 tree60

theorem checked52 : CheckTree geSystem51 graph tree52 := ⟨checked53, checked60⟩

def normal61 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]

def beta61 : ℤ := 20

def geSystem61 : LinearSystem 35 := leSystem51.append normal61 beta61

def leSystem61 : LinearSystem 35 := leSystem51.append (fun i => -normal61 i) (-beta61)

def normal62 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta62 : ℤ := 20

def geSystem62 : LinearSystem 36 := geSystem61.append normal62 beta62

def leSystem62 : LinearSystem 36 := geSystem61.append (fun i => -normal62 i) (-beta62)

def normal63 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta63 : ℤ := 20

def geSystem63 : LinearSystem 37 := geSystem62.append normal63 beta63

def leSystem63 : LinearSystem 37 := geSystem62.append (fun i => -normal63 i) (-beta63)

def leaf64_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf64_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf64_high1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf64_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf64_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf64_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf64_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf64_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 28, 34], coeff := tab [1, 1, 1] }

def leaf64_low6 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf64_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [7], coeff := tab [1] }

def leaf64_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 26, 34], coeff := tab [1, 1, 1] }

def leaf64_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf64_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_high9 : Dual 37 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 3, 8, 27, 28, 30, 33], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf64_data : Leaf 37 := {
  den := 1428928445218813507421471901203414208498055466062748990387858207845911484783563214137595096480304676
  productCount := 88
  products := tab [⟨1, 48, 86362602033785183063060880895408018628457415596034369094539682849522170032866942767156392052129920⟩, ⟨2, 17, 324961450643840963015288610782692166282034340033054835733735680540240165305488487579291397777383872⟩, ⟨2, 21, 80996952767903925700173578718240714408371437125848082089054913054593179595239137572386053255697152⟩, ⟨5, 33, 121791721431907905221092731957924524360681733529625244727670171535689782949329546484469594903156480⟩, ⟨5, 45, 73775167448821433555351908630514063344171379231987857788764383224715332009301849824314921866666320⟩, ⟨5, 50, 98545414232908484749072603905732033795481188955976521474647161621398338219321527170046792184875520⟩, ⟨11, 22, 611865950166635630307382847071102871373737689889479863463738722733887374354069430877611044296605312⟩, ⟨11, 40, 76604504171205118615116066821687757124386635397397503837786442376371465322568867674308802896448640⟩, ⟨11, 41, 361068278493156625572542900869657962535593711147838706370817422822489072561653875088101553085982080⟩, ⟨11, 48, 97293566999258732656223612494327917512510137267003242492499712921939517865925674436687457934559520⟩, ⟨12, 17, 38058095811498555248128523784417092954913437381303281295898843289619939336517635795696037175514880⟩, ⟨12, 19, 16591100219183431394618899931879413527250824265447425966704021405054001790190561903810490411386880⟩, ⟨12, 22, 119542672428939965813254086829437029231642540328295701867284399979944650807229251259873755748450304⟩, ⟨12, 26, 65385322278419747972459445337006355012738355841883975465042117839197892936815455248429484323558590⟩, ⟨12, 27, 36205452019691884177235289441717427956954659793792049697188779818672531355916270539670907601706800⟩, ⟨12, 41, 222982537619367765650369697691154808954424792207711205438652255834406112435757786797191865755904640⟩, ⟨12, 46, 432794403373855292395566459941760638808519548611944963303318183370900874823799110912681464715787440⟩, ⟨12, 48, 47524673161103315815794437582032632706246471392294663904070416081273034507100736495532543902905600⟩, ⟨13, 21, 8295550109591715697309449965939706763625412132723712983352010702527000895095280951905245205693440⟩, ⟨13, 41, 210495124057712585972078201783587833478197184796825118182136114581621289110410982498169841586295936⟩, ⟨14, 14, 31224847693986091161386688750567538283791906386154891559864787423221429747953595237543442476893440⟩, ⟨14, 15, 13176410407166554569420056157477490174498253236429237758649031343844757313136741081650723750129360⟩, ⟨14, 19, 125885293452084795432934323227337752599637098411305401852852981576639453691297128602849573015146240⟩, ⟨14, 20, 29768927216191104767949015763189885209051609163784574195466330073130748003753377999284968472514480⟩, ⟨14, 21, 11221794552700311744986016413349066675663433820903085560594637514478606577331116313866584973932160⟩, ⟨14, 23, 127349851776817535804881590092679388084643741921205308340726052518287429526630765096639019205681280⟩, ⟨14, 27, 95635608694535202719080302609302938309394145974992962769687107636514529019932111997702890840833920⟩, ⟨14, 47, 1464045600796283841046672906386387797166472581825470862072114593760528590348526786850080416681040⟩, ⟨14, 50, 184195237150182460751684535034737414731006831700917052834447917327496503273224026370575742423683345⟩, ⟨16, 16, 439869223045211846571186949336686363536732732420100424679278608543275231697251406258091325190885600⟩, ⟨16, 20, 20492820821576145133607666653147665437261081666855613005483992540564582719663342351528635402200320⟩, ⟨16, 22, 1222757632755572393863139204756766996422713903983456908962294519552640625217819090663699412223225600⟩, ⟨16, 23, 91732397940262959877531781907311053681225699349143576780103654151276971626380779612611458404192768⟩, ⟨16, 27, 715794692688002248979426990658614575683312238354715014801306728362558473576178785063482468937608960⟩, ⟨16, 49, 95635608694535202719080302609302938309394145974992962769687107636514529019932111997702890840833920⟩, ⟨16, 50, 239085344857879931626508173658874058463285080656591403734568799959889301614458502519747511496900608⟩, ⟨17, 17, 262020808116998698914248284530673613776253799109028689501781092033205490402057067401451294254660480⟩, ⟨17, 21, 184437918622053583888379771576285158360428448079969644471910958061788330023254624560787304666665800⟩, ⟨17, 45, 212736049039025760555145535572519021572985412522223360258510374593756491663186195346668865605953280⟩, ⟨18, 38, 43520056031792071945021911369536481929984078371421103392356868330262210279598847024335385381137920⟩, ⟨18, 48, 280952824602577799837601770889460299115841915057284829273341216542727059500861373928735554984837120⟩, ⟨19, 27, 36205452019691884177235289441717427956954659793792049697188779818672531355916270539670907601706800⟩, ⟨19, 38, 348774679016097028215273151058643138289859948957515907884118596921561739999142939249405956898401280⟩, ⟨19, 48, 28202141573233678201214857038811470198048892892006438711494417964018603371976884420375233289750560⟩, ⟨20, 27, 20492820821576145133607666653147665437261081666855613005483992540564582719663342351528635402200320⟩, ⟨20, 33, 23424729612740541456746766502182204754663561309207533793153833500168457445576428589601286666896640⟩, ⟨20, 43, 237231914186171583942265515580015146994141008934561239920627433478540014979718039345653185047374080⟩, ⟨20, 44, 42938819891133747111031635424701270151286461298013142078268629688121813481206875778601356861857280⟩, ⟨20, 45, 7709937984049494760044349406293783219610488704289530007458905630451128979389364086145747230291520⟩, ⟨21, 21, 179314008643409948719881130244155543847463810492443552800926599969916976210843876889810633622675456⟩, ⟨21, 27, 123543476081550033490476828876925070100860185501905312811201213223563822057991180473378400969130240⟩, ⟨21, 44, 177117637306383256508802184239280523052849775125230833404181581942647264504743716337454284781191680⟩, ⟨21, 45, 248357907060794359778317502938612756601230567880717019002176239467262240488456753594034594113549376⟩, ⟨22, 22, 453032322707939473807456955065592431871637794342833852621233962859287059017618974957933407939305600⟩, ⟨22, 25, 20492820821576145133607666653147665437261081666855613005483992540564582719663342351528635402200320⟩, ⟨22, 26, 74164801369057423643333188060542274569263524560293748860677362119910514057793882904793001038790400⟩, ⟨22, 27, 728969125149528452647202986453913938482600126882020453436611170729847301003875044099872094785185280⟩, ⟨22, 33, 195176725808410852313169486808282555656338369855790591717643908449398588415586057258469868481448320⟩, ⟨22, 38, 371121782710256984911344316967446297913596974468461140785637961865278685276403467755201313353706240⟩, ⟨22, 42, 8784273604777703046280037438318326782998835490952825172432687562563171542091160721100482500086240⟩, ⟨23, 27, 127935061731121418725309263204225887506239450227210376870301706039381575279686648450899334873050880⟩, ⟨23, 42, 1952060801061711788062230541848517062888630109100627816096152791680704787131369049133440555574720⟩, ⟨25, 33, 16591100219183431394618899931879413527250824265447425966704021405054001790190561903810490411386880⟩, ⟨25, 43, 48791997778732737570882289250886836245079710629422521608178960510106982093956756135413411740316416⟩, ⟨25, 48, 29768927216191104767949015763189885209051609163784574195466330073130748003753377999284968472514480⟩, ⟨25, 50, 91975719950714585765801096978683231542449109692244753376337350846638449004700092025377006039217152⟩, ⟨26, 42, 119075708864764419071796063052759540836206436655138296781865320292522992015013511997139873890057920⟩, ⟨27, 27, 275927159852143757297403290936049694627347329076734260129012052539915347014100276076131018117651456⟩, ⟨27, 28, 36205452019691884177235289441717427956954659793792049697188779818672531355916270539670907601706800⟩, ⟨27, 31, 36205452019691884177235289441717427956954659793792049697188779818672531355916270539670907601706800⟩, ⟨27, 44, 36205452019691884177235289441717427956954659793792049697188779818672531355916270539670907601706800⟩, ⟨27, 47, 95635608694535202719080302609302938309394145974992962769687107636514529019932111997702890840833920⟩, ⟨28, 38, 13660693177602036604794959432438953059603032885866726208244587414056174992162161988199603123142400⟩, ⟨33, 41, 203924631060862884520945217529550007623010822171211716297787442993426309943299522053393311666993664⟩, ⟨33, 47, 415717630407431936678259597667279587763751835683703390659286233226940892285162193440623646327942400⟩, ⟨33, 50, 172973134982499892967451123171377017214699876404306157430499096845980767348124891111634764177136768⟩, ⟨37, 50, 102464104107880725668038333265738327186305408334278065027419962702822913598316711757643177011001600⟩, ⟨38, 41, 99049339646599494046084906993886345331935354126774128686733425516053216085215784979439076917639088⟩, ⟨38, 46, 243477487774598173181947221577527495639527538208589488627456245965542220094596318460605492938137600⟩, ⟨40, 44, 15906217139634579171000587272353779109845757772114948735239894361895464610539838337280280000156160⟩, ⟨40, 49, 87338095079165886533621962078777538970043198027616466176678771998123076307605100983874135959441280⟩, ⟨41, 43, 8784273604777703046280037438318326782998835490952825172432687562563171542091160721100482500086240⟩, ⟨41, 48, 137018623899180975370285880773038375756730694233309820954475163076327826428234726133695197352943360⟩, ⟨42, 42, 44887178210801246979944065653396266702653735283612342242378550057914426309324465255466339895728640⟩, ⟨43, 48, 30935132612289312995971760710613818856416517564015310091783567746098756688436500023999224969375872⟩, ⟨43, 50, 75386060288483948764878083083761435925080333997497626739598188386633261131807115508980639585072640⟩, ⟨44, 48, 40985641643152290267215333306295330874522163333711226010967985081129165439326684703057270804400640⟩, ⟨47, 48, 56605583229074306282524038538999182153400061964541117527995933843554827039256958593929447545166720⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 7⟩, 103442456289881237672186027780802153266299579327408483584736989898289912081754069317760773882406144, leaf64_low0, leaf64_high0⟩, ⟨⟨12935, 10⟩, 243720295448101039310636233593543599400653614501851149396720215399276770451637009424682437893268480, leaf64_low1, leaf64_high1⟩, ⟨⟨5767, 13⟩, 91243555226494181361038910965728997556418426159840911750923305669933280628371799554434891318164864, leaf64_low2, leaf64_high2⟩, ⟨⟨4801, 1⟩, 175657783289865242318677880248042443219368360455806849153389976034360158433495109896490026731432960, leaf64_low3, leaf64_high3⟩, ⟨⟨7104, 0⟩, 170042854885575293261835452804708442192202665780082327842049516886059704528157491220483812234554880, leaf64_low4, leaf64_high4⟩, ⟨⟨2544, 3⟩, 173461248971267398936318303389356446506589184165898576562044192541511858560332183341987412445613220, leaf64_low5, leaf64_high5⟩, ⟨⟨11580, 1⟩, 146554718602786977319133616064934819490715614344785596039218855744643682480016630150325998633917440, leaf64_low6, leaf64_high6⟩, ⟨⟨11580, 6⟩, 130158002561089028371547379812125280280368223828982851135821102577173646717400908163210317598637568, leaf64_low7, leaf64_high7⟩, ⟨⟨9246, 0⟩, 164930195322390758183202718589930477399280825438577661324013661201901100278200533471012940750682880, leaf64_low8, leaf64_high8⟩, ⟨⟨11548, 1⟩, 29717334621362350686895377954241549186158972059514583598940391892761370624197479597206484991626240, leaf64_low9, leaf64_high9⟩] }

def tree64 : ProofTree 37 := .leaf leaf64_data

theorem checked64 : CheckTree geSystem63 graph tree64 := by decide +kernel

def leaf65_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf65_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf65_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf65_high1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf65_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf65_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf65_low3 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf65_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf65_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf65_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf65_low5 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf65_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf65_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf65_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf65_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf65_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf65_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf65_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf65_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf65_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf65_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 27, 34], coeff := tab [1, 1, 1] }

def leaf65_high10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf65_low11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf65_high11 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf65_data : Leaf 37 := {
  den := 904293
  productCount := 82
  products := tab [⟨1, 42, 45576⟩, ⟨2, 15, 7784⟩, ⟨4, 15, 21808⟩, ⟨4, 36, 227292⟩, ⟨4, 38, 206892⟩, ⟨5, 48, 11098⟩, ⟨5, 49, 3554⟩, ⟨9, 27, 21296⟩, ⟨9, 50, 185468⟩, ⟨11, 22, 176532⟩, ⟨11, 41, 60238⟩, ⟨12, 14, 37578⟩, ⟨12, 17, 3342⟩, ⟨12, 29, 41068⟩, ⟨12, 41, 5022⟩, ⟨12, 47, 146838⟩, ⟨12, 50, 14894⟩, ⟨13, 22, 201076⟩, ⟨13, 27, 41696⟩, ⟨14, 15, 8978⟩, ⟨14, 23, 3342⟩, ⟨14, 38, 25568⟩, ⟨14, 44, 50962⟩, ⟨14, 48, 3992⟩, ⟨15, 15, 174300⟩, ⟨15, 21, 15062⟩, ⟨15, 27, 163788⟩, ⟨15, 43, 33326⟩, ⟨15, 45, 45788⟩, ⟨15, 48, 7972⟩, ⟨15, 50, 41170⟩, ⟨16, 17, 21296⟩, ⟨16, 22, 174864⟩, ⟨16, 23, 21296⟩, ⟨16, 34, 21296⟩, ⟨16, 49, 185468⟩, ⟨17, 17, 188810⟩, ⟨17, 43, 97068⟩, ⟨17, 48, 41326⟩, ⟨18, 41, 60238⟩, ⟨18, 48, 146242⟩, ⟨19, 38, 62832⟩, ⟨20, 20, 33862⟩, ⟨20, 43, 112602⟩, ⟨20, 48, 40730⟩, ⟨22, 22, 103768⟩, ⟨22, 25, 175286⟩, ⟨22, 28, 40004⟩, ⟨22, 33, 38942⟩, ⟨22, 39, 74620⟩, ⟨22, 41, 68374⟩, ⟨22, 48, 3650⟩, ⟨22, 50, 104020⟩, ⟨23, 42, 44878⟩, ⟨23, 49, 42022⟩, ⟨25, 25, 72644⟩, ⟨25, 34, 130838⟩, ⟨25, 41, 61210⟩, ⟨25, 43, 97068⟩, ⟨25, 48, 50366⟩, ⟨26, 37, 36830⟩, ⟨26, 42, 30894⟩, ⟨26, 48, 33640⟩, ⟨26, 49, 18704⟩, ⟨27, 46, 87192⟩, ⟨27, 47, 26884⟩, ⟨27, 49, 142876⟩, ⟨27, 50, 206892⟩, ⟨28, 28, 124742⟩, ⟨28, 48, 42022⟩, ⟨33, 47, 91306⟩, ⟨34, 43, 36830⟩, ⟨37, 49, 124920⟩, ⟨38, 38, 6868⟩, ⟨38, 40, 180692⟩, ⟨38, 47, 48290⟩, ⟨40, 41, 73660⟩, ⟨40, 44, 144316⟩, ⟨41, 44, 91400⟩, ⟨41, 48, 24962⟩, ⟨44, 50, 14886⟩, ⟨47, 47, 6710⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 7⟩, 134051, leaf65_low0, leaf65_high0⟩, ⟨⟨2544, 3⟩, 129550, leaf65_low1, leaf65_high1⟩, ⟨⟨3384, 6⟩, 56608, leaf65_low2, leaf65_high2⟩, ⟨⟨2424, 10⟩, 30934, leaf65_low3, leaf65_high3⟩, ⟨⟨13831, 3⟩, 18108, leaf65_low4, leaf65_high4⟩, ⟨⟨11576, 2⟩, 150488, leaf65_low5, leaf65_high5⟩, ⟨⟨4803, 2⟩, 43931, leaf65_low6, leaf65_high6⟩, ⟨⟨4803, 11⟩, 62371, leaf65_low7, leaf65_high7⟩, ⟨⟨7136, 0⟩, 38492, leaf65_low8, leaf65_high8⟩, ⟨⟨7104, 0⟩, 60491, leaf65_low9, leaf65_high9⟩, ⟨⟨9246, 0⟩, 124742, leaf65_low10, leaf65_high10⟩, ⟨⟨4801, 8⟩, 54527, leaf65_low11, leaf65_high11⟩] }

def tree65 : ProofTree 37 := .leaf leaf65_data

theorem checked65 : CheckTree leSystem63 graph tree65 := by decide +kernel

def tree63 : ProofTree 36 := .split normal63 beta63 tree64 tree65

theorem checked63 : CheckTree geSystem62 graph tree63 := ⟨checked64, checked65⟩

def leaf66_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 28, 34], coeff := tab [1, 1, 1] }

def leaf66_high0 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf66_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 28, 34], coeff := tab [1, 1, 1] }

def leaf66_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf66_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_low3 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf66_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_low5 : Dual 36 := { den := 3, massCoeff := 2, terms := 8, row := tab [0, 3, 8, 14, 27, 28, 30, 33], coeff := tab [1, 1, 1, 3, 1, 1, 1, 1] }

def leaf66_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf66_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf66_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf66_low9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf66_high9 : Dual 36 := { den := 2, massCoeff := 1, terms := 4, row := tab [1, 22, 33, 34], coeff := tab [1, 1, 1, 1] }

def leaf66_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf66_high11 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf66_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf66_high12 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf66_data : Leaf 36 := {
  den := 62440
  productCount := 72
  products := tab [⟨1, 16, 1814⟩, ⟨1, 25, 6710⟩, ⟨1, 42, 13046⟩, ⟨4, 36, 9586⟩, ⟨4, 37, 1646⟩, ⟨10, 38, 2914⟩, ⟨10, 41, 2872⟩, ⟨10, 46, 644⟩, ⟨11, 22, 15322⟩, ⟨11, 38, 2146⟩, ⟨12, 14, 552⟩, ⟨12, 15, 86⟩, ⟨12, 19, 638⟩, ⟨12, 22, 4466⟩, ⟨12, 40, 3456⟩, ⟨12, 46, 3694⟩, ⟨12, 47, 12788⟩, ⟨12, 48, 6664⟩, ⟨12, 49, 16254⟩, ⟨13, 17, 1470⟩, ⟨13, 38, 2678⟩, ⟨14, 15, 12512⟩, ⟨14, 26, 10328⟩, ⟨15, 15, 6318⟩, ⟨15, 21, 2810⟩, ⟨15, 27, 9942⟩, ⟨15, 38, 232⟩, ⟨15, 43, 1488⟩, ⟨15, 45, 8840⟩, ⟨15, 49, 12512⟩, ⟨16, 17, 5004⟩, ⟨17, 17, 16888⟩, ⟨17, 27, 6650⟩, ⟨17, 28, 690⟩, ⟨18, 47, 662⟩, ⟨18, 48, 6606⟩, ⟨19, 38, 1468⟩, ⟨19, 44, 5922⟩, ⟨20, 20, 4852⟩, ⟨20, 37, 1318⟩, ⟨20, 42, 4932⟩, ⟨20, 48, 9278⟩, ⟨21, 27, 15322⟩, ⟨21, 38, 2308⟩, ⟨22, 22, 1070⟩, ⟨22, 38, 6838⟩, ⟨22, 39, 13676⟩, ⟨22, 49, 15322⟩, ⟨25, 26, 638⟩, ⟨25, 32, 638⟩, ⟨25, 34, 5164⟩, ⟨25, 47, 1034⟩, ⟨25, 48, 2702⟩, ⟨27, 38, 9586⟩, ⟨27, 40, 6650⟩, ⟨27, 44, 1290⟩, ⟨28, 28, 13286⟩, ⟨28, 38, 7478⟩, ⟨28, 39, 5004⟩, ⟨28, 44, 25756⟩, ⟨28, 48, 5170⟩, ⟨33, 47, 1488⟩, ⟨38, 38, 2146⟩, ⟨38, 43, 8148⟩, ⟨41, 47, 3838⟩, ⟨41, 48, 2350⟩, ⟨43, 47, 2976⟩, ⟨44, 49, 2308⟩, ⟨45, 47, 3022⟩, ⟨45, 48, 1542⟩, ⟨46, 47, 3694⟩, ⟨47, 49, 2968⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 3⟩, 2505, leaf66_low0, leaf66_high0⟩, ⟨⟨13831, 7⟩, 2460, leaf66_low1, leaf66_high1⟩, ⟨⟨9246, 0⟩, 11070, leaf66_low2, leaf66_high2⟩, ⟨⟨11576, 2⟩, 6285, leaf66_low3, leaf66_high3⟩, ⟨⟨12935, 10⟩, 4074, leaf66_low4, leaf66_high4⟩, ⟨⟨9276, 8⟩, 1871, leaf66_low5, leaf66_high5⟩, ⟨⟨6849, 8⟩, 3860, leaf66_low6, leaf66_high6⟩, ⟨⟨7136, 0⟩, 3672, leaf66_low7, leaf66_high7⟩, ⟨⟨3384, 6⟩, 4793, leaf66_low8, leaf66_high8⟩, ⟨⟨5767, 6⟩, 199, leaf66_low9, leaf66_high9⟩, ⟨⟨4803, 2⟩, 5070, leaf66_low10, leaf66_high10⟩, ⟨⟨2544, 3⟩, 11809, leaf66_low11, leaf66_high11⟩, ⟨⟨4803, 8⟩, 4772, leaf66_low12, leaf66_high12⟩] }

def tree66 : ProofTree 36 := .leaf leaf66_data

theorem checked66 : CheckTree leSystem62 graph tree66 := by decide +kernel

def tree62 : ProofTree 35 := .split normal62 beta62 tree63 tree66

theorem checked62 : CheckTree geSystem61 graph tree62 := ⟨checked63, checked66⟩

def normal67 : IVec := tab [1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta67 : ℤ := 20

def geSystem67 : LinearSystem 36 := leSystem61.append normal67 beta67

def leSystem67 : LinearSystem 36 := leSystem61.append (fun i => -normal67 i) (-beta67)

def leaf68_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf68_high0 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf68_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf68_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf68_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf68_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf68_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf68_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf68_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf68_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf68_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf68_high6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf68_low7 : Dual 36 := { den := 3, massCoeff := 1, terms := 7, row := tab [3, 8, 14, 28, 32, 34, 35], coeff := tab [1, 3, 1, 1, 1, 1, 2] }

def leaf68_high7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_low8 : Dual 36 := { den := 2, massCoeff := 0, terms := 4, row := tab [7, 24, 33, 35], coeff := tab [1, 1, 1, 1] }

def leaf68_high8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_high9 : Dual 36 := { den := 3, massCoeff := 3, terms := 7, row := tab [8, 12, 14, 31, 33, 34, 35], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf68_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf68_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf68_low11 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf68_high11 : Dual 36 := { den := 2, massCoeff := 2, terms := 4, row := tab [7, 32, 34, 35], coeff := tab [1, 1, 1, 1] }

def leaf68_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf68_high12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf68_low13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf68_high13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf68_low14 : Dual 36 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 34, 35], coeff := tab [1, 1, 1] }

def leaf68_high14 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf68_data : Leaf 36 := {
  den := 26058348863976879870514620639031818587456101512053085081015403177725815050372267981339762213294497930585186195845
  productCount := 83
  products := tab [⟨2, 17, 6969141365956659349772685607632064000025772293756738758202462599972763027519937262922350032228614011577564394000⟩, ⟨2, 27, 310682904152023691611715654639464785331285643627592578607094814279871765886977051570697649334107849411349984000⟩, ⟨2, 28, 6423730302533964270225258038339119860893320549027950507560530744322720703627072607563209594923765958497581093600⟩, ⟨2, 43, 579663932140062403383739445625351258981349680388084131117029025328547397374059054004883556555877157862784184000⟩, ⟨4, 21, 2803362488442648982623561426520647408961148332047996115768908098043683990234446965334131234394926694994100528000⟩, ⟨5, 14, 338760871614762832741124456927506415305600583670436257898711008120415176729012602606399449392677846301900738804⟩, ⟨5, 32, 503403393133825887814608021658007784982098769440333600024308316262854720663742503873146034936671624749328020950⟩, ⟨5, 41, 145849973427710748883951402236297251136165578503345116776138493737262561737519777241561186592714342552483096500⟩, ⟨5, 47, 677307856537987353686347961867054813301737460774312206679523219434693081958459375936187471162883203171221092000⟩, ⟨9, 14, 1162462241743538459506289243102681436564828997439300856386769258634538782026923429018242319906243681905292784000⟩, ⟨9, 48, 927780429523641956780883842502101399384235940035726831587324742411234706450022607757464555374087933429830554000⟩, ⟨10, 41, 2920112594988104214581567028765140268211810301731861676329090867140923861468378891197105507448581714284506820000⟩, ⟨11, 14, 3233068062748261431009013713757457676136672873357857013730778852074968283346178684924598677158597502404091800000⟩, ⟨11, 22, 1746190059869911508974868334677868120131961771497094112879953650105232869737178363950512625735452815989179066000⟩, ⟨11, 28, 275960211951977170858590852844471652174933560536838566890605964953206823822074737372837908268211907845141996000⟩, ⟨11, 40, 801075923974261810627224338262290869410934750646462148320779960779949645902519716832492786156005478805440612000⟩, ⟨11, 41, 3233068062748261431009013713757457676136672873357857013730778852074968283346178684924598677158597502404091800000⟩, ⟨12, 19, 1350694907731719939938354831666611205633533397888542893498701870362445030233347924425009960624311163899438908000⟩, ⟨12, 22, 4312034352289744551273840026892122203151354958325659918251841228530467402380768572502295183595019336914270424000⟩, ⟨12, 25, 1132979503728303788431854370995004733463547102576709892637829458596706276685660878282272405995578081277259996000⟩, ⟨12, 26, 544303469154067616374572334890550576911991297321448094635406319534710065039586427164329302097092341919101408000⟩, ⟨12, 27, 365550501202919659193443995451294112400062291612926438305993071811762946986756315437767249229034210592462644000⟩, ⟨12, 28, 232406052046831546344995768409231740197650687708043054900067581250606415730391975032261006358067298723540512000⟩, ⟨12, 41, 896509010977671575708692105489166589552577409149002093945071475265742351964571107815100871716684490918932795000⟩, ⟨12, 46, 3106829041520236916117156546394647853312856436275925786070948142798717658869770515706976493341078494113499840000⟩, ⟨12, 47, 5741709688385810724425838253008583310264416672380275557605271324074833503881569535701685582926743157659334556000⟩, ⟨14, 36, 1716220296642202109627284779719583783082550516940795764788755107309795663742929851914141131125022174192838730500⟩, ⟨14, 42, 808267015687065357752253428439364419034168218339464253432694713018742070836544671231149669289649375601022950000⟩, ⟨16, 16, 1833906267082311696823410757633485566931993591568520595448139663751460732638491994469995760277621476895597604000⟩, ⟨16, 17, 4318688726290191687927040397303992762106835444372458776150378020549804543433825314126527120606740045767533187000⟩, ⟨16, 22, 11902623942016473268703723386841723176478179988107510743917461667271806428619348819960353140098000859969749724000⟩, ⟨16, 25, 365550501202919659193443995451294112400062291612926438305993071811762946986756315437767249229034210592462644000⟩, ⟨16, 27, 1934835455814054336958664415553870642771081228886924792956546042248087654181989588346187157790236818105399772000⟩, ⟨16, 49, 3357064928681753358331344630424480762511840728437431846612195840361518281288241208511147171302631569233359608000⟩, ⟨17, 17, 3620959435312191798895629587111113702791455169874021759012350443092323741759042070614720955503682442656896258000⟩, ⟨17, 25, 607020632613167753535868731215293717429720743809817945805958545204890883681834946434096031165684096790811512000⟩, ⟨17, 27, 3789387623027533985611720097411579576663935428737641254459991356541573383576144650669193963479234259889481142000⟩, ⟨17, 44, 1048331609771591436422577895001125069469144158131323521348796223184308681301100008065780789455678569457694594000⟩, ⟨17, 45, 405701642652410578133083181949109479407904890623276955567318572599299612849116889348981376518177061439402082400⟩, ⟨19, 45, 808267015687065357752253428439364419034168218339464253432694713018742070836544671231149669289649375601022950000⟩, ⟨19, 48, 5848691971468554890060439341825324435190710931745993512439284071822552623868422711666041775839395295126833268240⟩, ⟨19, 49, 1959546344838794547010766596800067553523364447860246265498937229842060591998550674707202010897365256668189782000⟩, ⟨20, 49, 4467176328985883508674168662780304377656271433016741862400584722467013319503462891512959772211136434750339412800⟩, ⟨21, 21, 6399866606034180259836308990978000831201860369062845207014309200840047579495893727996545994903519296416937034400⟩, ⟨21, 27, 3332762467664023530724518245394168002464270983511147629803725930071479389928313620808174922369671274331194812000⟩, ⟨21, 45, 3451711937850567436954688789654359399038142773934576135794726429174536007428076009089950721613893630441492244000⟩, ⟨21, 49, 2864191719554526603083114605985216707656768860608794620827961109771414789983362522036865371191407520125487015750⟩, ⟨22, 22, 5188645072384046110738802097255884509445890491888914773805988892245977860042738977974123629227536788150283610000⟩, ⟨22, 25, 4426703610263474598063304167534276704925523786964495050510205698933903346053827893628357645169585934775251400000⟩, ⟨22, 28, 2343247531741949230648207334740056301457940829205164336091262787237218873021196297098529286198606450269557883200⟩, ⟨23, 48, 147556787008782486602110138917809223497517459565483168350340189964463444868460929787611921505652864492508380000⟩, ⟨25, 25, 218063000717581482292323435421632710206373082504303996072552950190161040701005859418345316635132183007338744000⟩, ⟨25, 28, 513107454571749395042274412743166700668441866427145689774094353963627877767627008167217601590121156359040392000⟩, ⟨25, 36, 907962668493065753795562736337460239361030779068443467967598520826628723476313595835967433376247242835434840000⟩, ⟨25, 37, 388933262473895330357203739296792669696441542675586978069702649966033497966719405977496497580571580139954924000⟩, ⟨25, 43, 1352518784727559885844255217969815339255791523837248833771803332926863894313332190336968789164271411905379580000⟩, ⟨26, 42, 138609194605058442201769417728112281221604166804597486865266369934703427466862767023895028393076041858388191000⟩, ⟨27, 39, 163718504203671123354550683976241521694208900686477450454471691399314624274996022202045646101978822215981025600⟩, ⟨27, 44, 3357064928681753358331344630424480762511840728437431846612195840361518281288241208511147171302631569233359608000⟩, ⟨28, 33, 1213906611137468344748415397494647928710943324189332027826245848496471010734636655302434720709547944225635710000⟩, ⟨28, 40, 1556743266161747283325846655211318192213549135748258527806264372980928884069388583406031435770547545443300098400⟩, ⟨28, 44, 2430329090899055794874547718092911708051339380656776660891509823103815536517427997973371896798804796107697608000⟩, ⟨32, 49, 2817138225486593203668394652203795553476927930731278651964332707862080471758940562215380036529545499392105936000⟩, ⟨33, 36, 1162462241743538459506289243102681436564828997439300856386769258634538782026923429018242319906243681905292784000⟩, ⟨33, 46, 1043384527957997482840146167482887242028491826196769871097901002911881656207015023042733346862794629404483680000⟩, ⟨33, 47, 2360908592140519785633762222684947575960279353047730693605443039431415117895374876601790744090445831880134080000⟩, ⟨36, 36, 1501677918500904343311373081556091019607616668160995145835224807834956454861333570875825460150071287387825960800⟩, ⟨36, 41, 2040562026820712220011657290405818049052864728661968505047180675694808553353433666493574216935951210935340225600⟩, ⟨36, 42, 2748948824797430723666305619798573623533664140500427615229646908936228090397723431554819898362103465989190077000⟩, ⟨36, 49, 739998783368182190415937337647852990213513523386816603305032628130100245624305888046433498439302519617196184000⟩, ⟨37, 37, 922970315906174278651687740243864540838072610127426004628219983980787875930467539568793341365937279907094920000⟩, ⟨37, 42, 4228494744125819811970601603621198404971470650645794572918759285448657066944240929631330655094314501231356898000⟩, ⟨37, 47, 3472729761427736762337717956787294067800591770322801163906934182211747996374184996658788867675825000628395118000⟩, ⟨37, 49, 3049812975221226642341747247552479408449281607973158333219164631511430081093104912353909572879948701749305796640⟩, ⟨40, 41, 2287920981873233762044257800492763264497083145568247685132948655843519744595559196622467994319462693206416708000⟩, ⟨40, 49, 3408499519655192409923680027508178797297506684123182082070769637044099473742093697110802639134376252956482604000⟩, ⟨41, 46, 1506595871124789406030367375562950619873367774518494311195058016677847104543459112234028188700758005295885348000⟩, ⟨41, 49, 1021389562657576380123993337469868588861107287448551531352897511920849779082450058109747083596013606940404237600⟩, ⟨42, 48, 3272099656002015025894720112298735304359926503508228721702899298730880911033171885992220912323084050163826524000⟩, ⟨45, 47, 3959542655237487655415740405646178880195331497446657559855063731277579987741705744750123434459870930801437206800⟩, ⟨46, 49, 2089413033350684293643616457250999652181639815493206292171730877502851666081423011537201305459318730827503684000⟩, ⟨48, 49, 2602516299217128036423491346434108184165945585176206846853093532295122996637740865093977844245924555456343704000⟩, ⟨49, 49, 2887752508183486700857971826863257447297589712636152391261591707135668240839969415357981910796117220353121784000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨7136, 0⟩, 177068144410538983922532166701371068197020951478579802020408227957356133842153115745134305806783437391010056000, leaf68_low0, leaf68_high0⟩, ⟨⟨13831, 3⟩, 451620946026880192962437617554334642455140092881530806424091465298513767136398616992933541384719165847088040000, leaf68_low1, leaf68_high1⟩, ⟨⟨13831, 7⟩, 216638598693891817027943650510921332645642617001009848829798744458515095660797388840196980243810060671780118000, leaf68_low2, leaf68_high2⟩, ⟨⟨13863, 7⟩, 1347288363197718124200805386946140559465479089192733201459613088848290061682948560176775383170025385428065796000, leaf68_low3, leaf68_high3⟩, ⟨⟨4801, 8⟩, 3738239179317157316595573950790848078684436565674568452043770286951017254279075840280042252661849773931566751200, leaf68_low4, leaf68_high4⟩, ⟨⟨9246, 0⟩, 3709721083388161362816800943917671748805989297673046627630115206446854232342285445208968329353576842515472834125, leaf68_low5, leaf68_high5⟩, ⟨⟨9278, 0⟩, 1192220262093182417892343488432652039788438454345426749769219234209605951283603930741476191929987392716593852000, leaf68_low6, leaf68_high6⟩, ⟨⟨4805, 1⟩, 2470665500974601642394330014745815331112815595779980964446357978585661809087335618293542151893756137883685036000, leaf68_low7, leaf68_high7⟩, ⟨⟨4743, 6⟩, 1039371510542774415598453297607953060328382242249859217747524460592989803683141888338722833990245419291389512000, leaf68_low8, leaf68_high8⟩, ⟨⟨11576, 1⟩, 1151423356114578501266791535173993182612953683316330751355189473038978239329380939091518700976901445391075856400, leaf68_low9, leaf68_high9⟩, ⟨⟨12935, 10⟩, 2972602520152334828611576431158745752539173212834597362757919957295950838533785800648747305212101899173374004320, leaf68_low10, leaf68_high10⟩, ⟨⟨11576, 6⟩, 2985345993319045127965099769786837715165113433391447231668999175370350325169789925881638164924270788918916144800, leaf68_low11, leaf68_high11⟩, ⟨⟨12967, 10⟩, 488788343929678539440706223360095828739255959845520797761689614025308217843286287465271096607705432485382976000, leaf68_low12, leaf68_high12⟩, ⟨⟨2544, 3⟩, 3934579811214876770222504164618791190716229170581990047947709728740541847004906465915911350524247643643553897000, leaf68_low13, leaf68_high13⟩, ⟨⟨3384, 6⟩, 182775250601459829596721997725647056200031145806463219152996535905881473493378157718883624614517105296231322000, leaf68_low14, leaf68_high14⟩] }

def tree68 : ProofTree 36 := .leaf leaf68_data

theorem checked68 : CheckTree geSystem67 graph tree68 := by decide +kernel

def normal69 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1]

def beta69 : ℤ := 20

def geSystem69 : LinearSystem 37 := leSystem67.append normal69 beta69

def leSystem69 : LinearSystem 37 := leSystem67.append (fun i => -normal69 i) (-beta69)

def normal70 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1]

def beta70 : ℤ := 20

def geSystem70 : LinearSystem 38 := geSystem69.append normal70 beta70

def leSystem70 : LinearSystem 38 := geSystem69.append (fun i => -normal70 i) (-beta70)

def normal71 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta71 : ℤ := 20

def geSystem71 : LinearSystem 39 := geSystem70.append normal71 beta71

def leSystem71 : LinearSystem 39 := geSystem70.append (fun i => -normal71 i) (-beta71)

def leaf72_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf72_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf72_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf72_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf72_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf72_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf72_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf72_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf72_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf72_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf72_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf72_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf72_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf72_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf72_low7 : Dual 39 := { den := 3, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 8, 9, 22, 24, 27, 36], coeff := tab [1, 1, 1, 1, 1, 2, 1, 1, 1] }

def leaf72_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf72_low8 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 3, 8, 27, 28, 33, 36], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf72_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_low9 : Dual 39 := { den := 3, massCoeff := 1, terms := 8, row := tab [3, 5, 14, 24, 28, 33, 35, 36], coeff := tab [1, 3, 1, 1, 1, 1, 1, 3] }

def leaf72_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf72_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf72_high11 : Dual 39 := { den := 3, massCoeff := 3, terms := 7, row := tab [5, 11, 14, 29, 34, 35, 36], coeff := tab [3, 1, 1, 1, 1, 1, 2] }

def leaf72_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf72_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 5, row := tab [27, 33, 34, 36, 37], coeff := tab [1, 1, 1, 1, 1] }

def leaf72_data : Leaf 39 := {
  den := 783076227537343138769611860201981276336507110942050838040606936919590341939800789066402931813757308203396358641093166741807986997734475643750
  productCount := 83
  products := tab [⟨0, 50, 68396278119047417511863859533480488401933143123713098395216070663517173167418222912248991996710159382292337099641286525560746079640398668000⟩, ⟨1, 50, 39114478364111237156469293423466585501910679287904002701750861962575156573605156065729416599338892134446311352318902648945271473103160520000⟩, ⟨2, 17, 86600300308959270663785340306159609014962578147773822452323024850345870066708904236378689610838813908423341057448626383429514132550656523200⟩, ⟨5, 20, 40648833505423467958151637726945146995816444834670512731397359398651870146628022290585417082235532271454191271077883749896263739332694064000⟩, ⟨5, 28, 68717030079068385450278927311278385931200614345738300907362779841575158479943274589526051890820794419535421742267376335989812451049569920000⟩, ⟨5, 43, 99091740066659573839753424226330447760205327858446018042763176203518153247568443114342916979832123083844343815586244837249587005688339080000⟩, ⟨5, 46, 147457335943564363500117084747490031436531418159168101483452869581582642144728489017538607070994550649908927469052354997735628216107440160000⟩, ⟨5, 51, 81415423348353594389506257586196564635541265947931846936869741323927339498637762518119500376345248107869543794731514165520077611007544480000⟩, ⟨12, 22, 61115074553281748896498720797459152419951118703041835646994407800048145955594711239058842326155980989018398304208270772285424380079531000000⟩, ⟨12, 41, 284330783894948329917910638428106785184318757293903040702744347366049469894004671819007264274260046518511513726039206323025048534815478480000⟩, ⟨12, 47, 58731586645703760689535270686358245475573025073623204056761625895846268263326517500735547475435897730446680770344148212166292829256429291000⟩, ⟨14, 27, 47539901500738288585121298363325392627782549806642728410194907976401701123771886003968065410133610304577414451543324016593289305300313760000⟩, ⟨14, 38, 25319236737177910689868938864018951090316315659144722303145889531696620652396343187384069735368824271786097945644898382458140095753349040000⟩, ⟨14, 43, 30583080404751530061011857294712070271624185718364943530756310846757906050104935457731425886489402038464869739953102186534006543497695280000⟩, ⟨14, 48, 64168046107597432012845819262788978364814230732941892140923172450696985052496346890029733205332088567407602662591482113444204608595795280000⟩, ⟨15, 15, 142778985767956781479936141921020512610088700506236868207181138222721175768722716691830222941686146890286460965773525340469716087953918800000⟩, ⟨15, 17, 61115074553281748896498720797459152419951118703041835646994407800048145955594711239058842326155980989018398304208270772285424380079531000000⟩, ⟨15, 21, 36201140187132893855674619401161611160937144408721520748693297389167205093372387105076249863204608495652455300455436043184414071561140520000⟩, ⟨15, 22, 148775153211502898948454588483852992957268929494303256226259199618344007971902224007754258700662362439423108873331273821687810996054577880000⟩, ⟨15, 27, 138970514879975095716083457398706834364736172005192933542759903528199620679420492114416506702439870686127357315743899994985030919930705928000⟩, ⟨15, 49, 11337362468663945531244312852244266620586313009730780514231820234978941822634556980493590688122751716322006629228791106105868315885418960000⟩, ⟨16, 22, 231131647886176326942664501379500877936175781493847557815155884582772391990771023350912286687471668014092664411927044359185998212051733480000⟩, ⟨16, 28, 47539901500738288585121298363325392627782549806642728410194907976401701123771886003968065410133610304577414451543324016593289305300313760000⟩, ⟨16, 50, 971572980077812418354595048574991653855633169125280464131705970154611551088941563287602108774787390081830947400234048174793926042289980000⟩, ⟨16, 51, 1943145960155624836709190097149983307711266338250560928263411940309223102177883126575204217549574780163661894800468096349587852084579960000⟩, ⟨17, 17, 116051733291911302831124433398945531780838554217573220299075041823568060119790715488769840138378008866570210333924351607484797579839139320000⟩, ⟨17, 21, 18756594537550103214222840937759120311560247528502420457249221842984836171920644311612150890358769734274389068373380666560093518325406560000⟩, ⟨17, 47, 140843133442934677912554605962489797303532434229312239944272484162700883125483255397447356056201193598193479065573496911669766976634123000000⟩, ⟨17, 49, 20308294137518589450046774096251122225301875889911204722255057363708944766018851141333176858726105715922088786426054015271885487294754250000⟩, ⟨17, 51, 94607500019395212593988235076908816475803437518914571128116813644026684124337771412668106778612849613638193904382120724542194190668251330000⟩, ⟨18, 50, 142532044679081217947480314299513229562418476267179795712340847998484876584803825483583769747667417761255328065075020643372873390058429400000⟩, ⟨19, 19, 71826847202799528360058049161541776718821596659762904290148446285747859770212892394635568873762022578622338898854886702425593020119719640000⟩, ⟨19, 27, 971572980077812418354595048574991653855633169125280464131705970154611551088941563287602108774787390081830947400234048174793926042289980000⟩, ⟨19, 48, 141390856739657201659992318319010590959712838140204009766277988267778053226526801390659651329753087128853120373050727177437371625987700145000⟩, ⟨20, 23, 17064867790519252500591361942767528951740346268365095609712821083538867292007704842828730501337306846618890296468033378837663776055136840000⟩, ⟨20, 50, 59367668811541707556208937877907251744261541590666054642213917873057599688561100722765174343400907453159099695654734654897335711883755240000⟩, ⟨21, 22, 112031350249030294956916990326579312178838718348529811206539517604793459693050582515853934490715874283511009561928143988525298460431339110000⟩, ⟨21, 27, 95079803001476577170242596726650785255565099613285456820389815952803402247543772007936130820267220609154828903086648033186578610600627520000⟩, ⟨21, 50, 39114478364111237156469293423466585501910679287904002701750861962575156573605156065729416599338892134446311352318902648945271473103160520000⟩, ⟨22, 22, 269767834988905682648837312439860047612783225320169936560215387484160685039613521709642039520000739755399440831386368317941647408679639220000⟩, ⟨22, 25, 152959829339129397974161214526396562880473271246237360883851934392579099227913364757754292080399224096280102784760414310525093851142009760000⟩, ⟨22, 26, 105244149190479024470237842687779392044307015317958057383414910489139858087661792939814648475344509220845988320434464525977563460170974280000⟩, ⟨22, 28, 16953447691543353601102964734206503848619017547025254779271397165811293931681881340418508549610362231469144964635424226192331950713196084000⟩, ⟨22, 36, 371361235148092507452731608463571036684035622458648438022135366489199771836841210313929234896226982213133651606299768764212985587050961840000⟩, ⟨22, 38, 181306047444865468138466845468560757789946284299526475577523574194073865903208297046605630958652689217142462805003281837229278356325266120000⟩, ⟨22, 41, 199090124222724612506899222665621171103637373130926115446649579307953451740089889833001855848935246543887053458793722753106077387309929800000⟩, ⟨22, 46, 170990695297618543779659648833701221004832857809282745988040176658792932918545557280622479991775398455730842749103216313901865199100996670000⟩, ⟨22, 48, 3760325675595278795648516730619175380588909168379236754334477848473550589088532533060299158091133908311912334235719773488037956254913440000⟩, ⟨23, 23, 59049545738139898605101200226036905737235060012150166491717025262645126637528594548303334662077855413442138438861092556702382581618993100000⟩, ⟨25, 25, 19353881530903647375512256499940613211215445524894845443292804477718668882718497528759495999509928276192822560569681286645419690249266940000⟩, ⟨25, 47, 85806431553297692922299757172977294808283994079194184650304219393931427391810373086181012623686488882780257011992159799335151225722159106000⟩, ⟨25, 50, 61394085240308997840794202957473152603799002210294122640668152936457965757930652960768892294322325094226930298599749597784498104182720752192⟩, ⟨26, 26, 158915132570282384261823226307016605524777867354872891172329745700252331405251864794166273527666813744973903958877401845470327785763117560000⟩, ⟨26, 28, 30583080404751530061011857294712070271624185718364943530756310846757906050104935457731425886489402038464869739953102186534006543497695280000⟩, ⟨26, 50, 221837909898786631499661079079728972523410859579313329770582156358248416480931133147254192541778650539930805553707830829712154218154596000000⟩, ⟨26, 51, 206034195087751095967321312488434167595760208927629788424929897295912312052798670264677122192053350909228275283062132841067236941343118883750⟩, ⟨26, 52, 971572980077812418354595048574991653855633169125280464131705970154611551088941563287602108774787390081830947400234048174793926042289980000⟩, ⟨27, 36, 35341255622117860747463820840563948187993269244618871799793219066384136088779218765288215424648679552762848286192836612229914924968239320000⟩, ⟨28, 28, 47539901500738288585121298363325392627782549806642728410194907976401701123771886003968065410133610304577414451543324016593289305300313760000⟩, ⟨28, 42, 21185742677808971791816330107303575522250790607719793046527239802108874323444435170606009109375674532024854786897688733847560539611537620000⟩, ⟨28, 49, 47539901500738288585121298363325392627782549806642728410194907976401701123771886003968065410133610304577414451543324016593289305300313760000⟩, ⟨34, 46, 92216905672790975600042509957988493539509769098867836485520184804288863939843438032042944556025476487960039304787465661316444339373029260000⟩, ⟨34, 50, 137925085672413621086278271832003913669943604653390915668254416935784206659337669526640451390749423793401243369521985758969123368821587520000⟩, ⟨35, 38, 60596081459853086425710993565290253268448359202944575614119137829047737097082914881711279141322751626651337302736025933187444982566157205000⟩, ⟨36, 36, 107586389951589471533382928284319909129428063948679142566440215605003674596484011037383435315363055902620045855585376604869185062601867470000⟩, ⟨36, 41, 89719739332702815736331225520131987897427090583362106308438227174967232200558120913248222320651056228935975073718164862486142549698364360000⟩, ⟨36, 47, 98952273796683169789195227300182374366978517190127693109431352271868803464718606101457131549027801550207915313869588854194480293300592560000⟩, ⟨36, 48, 58871757496886824557529388277495138662865562126304882348066546244046378688775984129615584581582522784695956858101532814104637203550597380000⟩, ⟨36, 49, 47539901500738288585121298363325392627782549806642728410194907976401701123771886003968065410133610304577414451543324016593289305300313760000⟩, ⟨37, 46, 75598642191191240231824392140303266793087318248986759320178899149480321018975238070163546234319431201303559947255369890584420642394432360000⟩, ⟨38, 46, 151831569270242247514920826221143901194315934155906842942664406952380939381132128136780340505517459534979828053998219473671905593019782080000⟩, ⟨38, 47, 112899164513213773104628127699747956537911336542343173442445661231279125086967129756015162836216245126012024384710632555084489283233217860000⟩, ⟨38, 51, 61229088958484030348486701950112848506770231901170967192234342497727248120889099177721558410605325480301066372375243677978576886467608040000⟩, ⟨39, 41, 63559677535413018852358669629357518516749163451163509072874184112050071793818499688621196019202220228579134236376601603176841355282712240000⟩, ⟨41, 41, 61204936832781934765682723199202739753273816279436029923534599434643505827592230942950677597527773509244934992649861805683645632201560860000⟩, ⟨41, 52, 110121724960694551292878632536921710266699422013043507606428048554711752993737220313879151516442308244587526444395277897811799054855804920625⟩, ⟨42, 48, 19276007924743798380155165763727834412495762075445564408373046447867493173604600615626025838091781819223525996420643515787911492679033203200⟩, ⟨43, 47, 76798001830395056850196173887842507481456688735069998873793337184279150355046464470415185337654657268108199935498243107012730173304226940000⟩, ⟨43, 50, 67430065035251160378341298147368823737741705021381405346454220316700652426322063720706713519444199460903192618075945134519279941741021000000⟩, ⟨46, 50, 52074848887031356194820064347586566460984865393593137850411813843243031668026857842559331094907613211437458483115681392635943453794910120000⟩, ⟨47, 47, 58573887717234283771688417255286320765818897273272086899723907682853969115707305524323906189540979708155492904831141293299716668993753800000⟩, ⟨49, 52, 137020453076446888282130438223853756823310414549517681895734142476575898830683770907107686209223118475914941912501776771686705549435141920000⟩, ⟨50, 51, 230434820422046342855034478503417222481051270446800933622539380073478292770491406985429579454744336897513161459704388662863592813042681840000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 3⟩, 96084395330394700514577129957232303436520286419015466759528222324492872414440110430651202413801059681712361178477134089433607900624015200000, leaf72_low0, leaf72_high0⟩, ⟨⟨13831, 7⟩, 73414483307129700861919088357947806844466281342029005070952032369807835329158146875919434344294872163058350962930185265207866036570536613750, leaf72_low1, leaf72_high1⟩, ⟨⟨7136, 4⟩, 72314306765062548601128887357848953521969216777567655055712978016756847112398790280371026458211878939067602082562256202910299797869398560000, leaf72_low2, leaf72_high2⟩, ⟨⟨9231, 4⟩, 53219560714553569556860439456894203019936721749561479404185292073906003604308818447268457259294664610113497138175927182545508065345631720000, leaf72_low3, leaf72_high3⟩, ⟨⟨7136, 0⟩, 54329059417078438915359580539214963916798013624723219063671041498549977021896938038957922704549953243475398479744188138846012505532263140000, leaf72_low4, leaf72_high4⟩, ⟨⟨9278, 0⟩, 12177202972793443205166802534651629843420244433127618065995233439330167263528624043214706813088782623537589314425421479396520044343438290000, leaf72_low5, leaf72_high5⟩, ⟨⟨2424, 10⟩, 116537408828749233078910968260367774981665529585121610274890940581465937954120303617593019561829226836491327629611939892476464213823605640000, leaf72_low6, leaf72_high6⟩, ⟨⟨3384, 6⟩, 23769950750369144292560649181662696313891274903321364205097453988200850561885943001984032705066805152288707225771662008296644652650156880000, leaf72_low7, leaf72_high7⟩, ⟨⟨4833, 8⟩, 65935668999334783310496977485724433590040402369556195822559829488060259588765736903112672841445706391769662403296964728835339143032165940000, leaf72_low8, leaf72_high8⟩, ⟨⟨5088, 0⟩, 54684903766949497848729302315044921299416224463336316626407472901160398755425062849846878468748508128907523994733843772966753099866321500000, leaf72_low9, leaf72_high9⟩, ⟨⟨11326, 9⟩, 62595927039466759625605834989267080550366029986025818353046648589373945511756375367831252339235649565892057808523398855816168540153671240000, leaf72_low10, leaf72_high10⟩, ⟨⟨11326, 0⟩, 11829121177382429141900356633707602311293660639199034049700226766534998643167475830963856490520825323352805794631248381100965323113077400000, leaf72_low11, leaf72_high11⟩, ⟨⟨11576, 6⟩, 86184238468078889816395843132416906706723224649466055288859564881950248178948463378688469413669375543729474628208996743975837674810193520000, leaf72_low12, leaf72_high12⟩] }

def tree72 : ProofTree 39 := .leaf leaf72_data

theorem checked72 : CheckTree geSystem71 graph tree72 := by decide +kernel

def leaf73_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf73_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf73_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf73_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_high2 : Dual 39 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 8, 13, 27, 28, 30, 33], coeff := tab [1, 1, 1, 3, 1, 1, 1, 1] }

def leaf73_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [12], coeff := tab [1] }

def leaf73_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 37, 38], coeff := tab [1, 1, 1] }

def leaf73_high4 : Dual 39 := { den := 8, massCoeff := 10, terms := 11, row := tab [3, 8, 12, 13, 14, 18, 24, 32, 35, 36, 38], coeff := tab [1, 1, 10, 1, 2, 1, 3, 3, 2, 8, 1] }

def leaf73_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf73_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 28, 37], coeff := tab [1, 1, 1] }

def leaf73_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_low8 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 3, 8, 27, 28, 33, 36], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf73_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf73_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf73_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf73_low12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_high12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf73_low13 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf73_high13 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf73_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf73_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 5, row := tab [27, 32, 34, 36, 37], coeff := tab [1, 1, 1, 1, 1] }

def leaf73_low15 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 36, 37], coeff := tab [1, 1, 1] }

def leaf73_high15 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf73_low16 : Dual 39 := { den := 4, massCoeff := -1, terms := 8, row := tab [0, 1, 3, 9, 20, 22, 34, 36], coeff := tab [2, 1, 1, 1, 1, 2, 1, 1] }

def leaf73_high16 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf73_low17 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf73_high17 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf73_data : Leaf 39 := {
  den := 152166190
  productCount := 77
  products := tab [⟨1, 14, 2619772⟩, ⟨1, 21, 4450592⟩, ⟨1, 36, 6607084⟩, ⟨1, 37, 14613468⟩, ⟨1, 46, 18566328⟩, ⟨1, 50, 8034864⟩, ⟨2, 17, 1427780⟩, ⟨4, 15, 8896400⟩, ⟨4, 21, 18230476⟩, ⟨4, 49, 8606204⟩, ⟨5, 15, 19449334⟩, ⟨5, 17, 8176382⟩, ⟨5, 38, 4612034⟩, ⟨7, 50, 8139232⟩, ⟨9, 50, 53587560⟩, ⟨9, 51, 4018676⟩, ⟨10, 41, 4061262⟩, ⟨10, 50, 4192892⟩, ⟨12, 15, 12424244⟩, ⟨12, 17, 1722912⟩, ⟨12, 22, 73701302⟩, ⟨12, 29, 1722912⟩, ⟨12, 30, 22747890⟩, ⟨13, 46, 1066132⟩, ⟨14, 28, 9630192⟩, ⟨14, 48, 5179604⟩, ⟨15, 15, 21591412⟩, ⟨15, 27, 46996536⟩, ⟨15, 34, 13462468⟩, ⟨15, 36, 17721216⟩, ⟨15, 49, 24735420⟩, ⟨15, 51, 10764916⟩, ⟨17, 17, 17980472⟩, ⟨17, 44, 5575356⟩, ⟨17, 46, 7612308⟩, ⟨17, 51, 6387176⟩, ⟨18, 50, 24974448⟩, ⟨19, 51, 4533300⟩, ⟨20, 23, 4461616⟩, ⟨20, 38, 13174082⟩, ⟨20, 48, 973074⟩, ⟨20, 50, 28945420⟩, ⟨21, 22, 9754688⟩, ⟨21, 41, 13844996⟩, ⟨21, 48, 15272776⟩, ⟨21, 51, 13844996⟩, ⟨22, 22, 35729212⟩, ⟨22, 23, 45137108⟩, ⟨22, 25, 29174636⟩, ⟨22, 28, 3876316⟩, ⟨22, 29, 3134104⟩, ⟨22, 30, 16160020⟩, ⟨22, 36, 61579372⟩, ⟨23, 28, 21879860⟩, ⟨23, 51, 28362952⟩, ⟨25, 47, 11120656⟩, ⟨26, 26, 44293112⟩, ⟨26, 36, 9397744⟩, ⟨26, 41, 17442476⟩, ⟨26, 42, 1722912⟩, ⟨27, 27, 24707804⟩, ⟨27, 38, 16416512⟩, ⟨27, 46, 6864550⟩, ⟨27, 48, 12800916⟩, ⟨27, 49, 22578928⟩, ⟨28, 28, 4450592⟩, ⟨28, 41, 12249964⟩, ⟨28, 42, 3022812⟩, ⟨28, 46, 290720⟩, ⟨34, 47, 17402786⟩, ⟨36, 48, 1540644⟩, ⟨38, 52, 15100424⟩, ⟨41, 44, 13305142⟩, ⟨45, 50, 3979768⟩, ⟨46, 47, 8730114⟩, ⟨47, 50, 2869480⟩, ⟨48, 51, 20619020⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 18
  halves := tab [⟨⟨13831, 7⟩, 20471960, leaf73_low0, leaf73_high0⟩, ⟨⟨7152, 0⟩, 1357390, leaf73_low1, leaf73_high1⟩, ⟨⟨7120, 0⟩, 10996512, leaf73_low2, leaf73_high2⟩, ⟨⟨9223, 3⟩, 22008173, leaf73_low3, leaf73_high3⟩, ⟨⟨6640, 3⟩, 138383, leaf73_low4, leaf73_high4⟩, ⟨⟨7136, 0⟩, 9869548, leaf73_low5, leaf73_high5⟩, ⟨⟨4801, 8⟩, 11158668, leaf73_low6, leaf73_high6⟩, ⟨⟨13319, 3⟩, 4012525, leaf73_low7, leaf73_high7⟩, ⟨⟨4833, 8⟩, 7283240, leaf73_low8, leaf73_high8⟩, ⟨⟨9246, 0⟩, 6161080, leaf73_low9, leaf73_high9⟩, ⟨⟨11326, 9⟩, 4503474, leaf73_low10, leaf73_high10⟩, ⟨⟨11326, 8⟩, 11776600, leaf73_low11, leaf73_high11⟩, ⟨⟨11326, 0⟩, 2266650, leaf73_low12, leaf73_high12⟩, ⟨⟨2544, 3⟩, 8069975, leaf73_low13, leaf73_high13⟩, ⟨⟨11576, 6⟩, 3238664, leaf73_low14, leaf73_high14⟩, ⟨⟨2424, 10⟩, 14636321, leaf73_low15, leaf73_high15⟩, ⟨⟨3384, 6⟩, 8921627, leaf73_low16, leaf73_high16⟩, ⟨⟨10552, 6⟩, 5295400, leaf73_low17, leaf73_high17⟩] }

def tree73 : ProofTree 39 := .leaf leaf73_data

theorem checked73 : CheckTree leSystem71 graph tree73 := by decide +kernel

def tree71 : ProofTree 38 := .split normal71 beta71 tree72 tree73

theorem checked71 : CheckTree geSystem70 graph tree71 := ⟨checked72, checked73⟩

def normal74 : IVec := tab [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]

def beta74 : ℤ := 20

def geSystem74 : LinearSystem 39 := leSystem70.append normal74 beta74

def leSystem74 : LinearSystem 39 := leSystem70.append (fun i => -normal74 i) (-beta74)

def leaf75_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf75_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf75_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf75_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf75_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf75_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf75_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf75_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf75_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf75_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf75_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf75_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf75_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [5], coeff := tab [1] }

def leaf75_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf75_low12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf75_high12 : Dual 39 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 5, 8, 28, 33, 36, 37], coeff := tab [1, 1, 3, 1, 1, 1, 1, 1] }

def leaf75_data : Leaf 39 := {
  den := 82415433297403614104828295198788428489097208975307090280150396369842623263191390605003032837732520687620453357038656
  productCount := 84
  products := tab [⟨1, 46, 2897027455346942713405773016851262256148417808136478382440112464382694967859294258494208360874100584348969164050048⟩, ⟨2, 17, 5022190645247191907533984203512357925192637013835732325162210050728082467180646162017842349737294520551082050286115⟩, ⟨4, 15, 12016831528023938015970651052426989707910225960762197170217083587123928512928735559179060113400760793168305494656000⟩, ⟨5, 15, 6884344315129863455649057350142391379004655107393697086080013777388718393295788142047590027177981596006623702736000⟩, ⟨5, 22, 7792620897360915474625161143247361705413931730430545742892743241543982282330525364840713562403665675021680531289600⟩, ⟨5, 23, 1320155729079822786232016031903735463525377798626068228406190285000399545442075620832009254639622100103787337046400⟩, ⟨5, 43, 26896327589846154834569812215909905446201711924378512754890144234583663884394922933668618854330508409611765572787200⟩, ⟨5, 51, 23029972514098249223138129536722885064557827160917674796471835192739834701469179101750062525765719904974003399446400⟩, ⟨5, 52, 3296617449187900329047948605382470843203371988569096090362886597400997722046783121734788824442942044259171807367296⟩, ⟨7, 52, 1210014561284302730890356339659145089267143062688493671014110088768718576607709954959751199836316411024981495363200⟩, ⟨9, 41, 6494694702883771028695007442669270003593599705740746373676882562814465620880211313200331243807426581760596631362200⟩, ⟨11, 28, 4988004393544278352067047408419144329468650876789553919393638593041399579438048739901331096130998966554455279372800⟩, ⟨12, 22, 4832737621846136608028406332497863016214367313085585891631456792001462629178530230815397229549862682683602649543680⟩, ⟨12, 49, 3622656537569121240712031434486231695827881306119885813585589667473623870381080353554712993893342905779309678425600⟩, ⟨12, 51, 25515614931794894187677620784694046774019907032268545591044013911772428189216587629526229291354040590241267858880000⟩, ⟨14, 14, 3437469873263070027745826368786401438742071503848752281405858354360145132347866429072389160787401419497101833724800⟩, ⟨14, 19, 1059627037238967962908269194587222771029655282040066600473784977736034982086466003414753550713802799940448080939488⟩, ⟨14, 22, 16539152168544738045393619703874641135118958105916383446548495684239699455846956137955148013786869099599586448526400⟩, ⟨14, 27, 13943397066051542177242078693460601753730274271893457784012209173297271331919928611567082641148395353362055982822400⟩, ⟨14, 38, 4988004393544278352067047408419144329468650876789553919393638593041399579438048739901331096130998966554455279372800⟩, ⟨15, 15, 11871239000961609993203752749952420912053593430339491102602104586495820812551887407283306906672770573886654953991040⟩, ⟨15, 21, 1365058985170973221137866917342638030311955274769812045698917845714698849708812886846703446974303123916841328102400⟩, ⟨15, 22, 50670972943167605300676245271067139935021452801213931401082035792372565229516168274538370144839874677859688169132800⟩, ⟨15, 27, 11570406467230260073183248845128349909977312503033076036371466193409715825365579426111744435616770120817576539091200⟩, ⟨16, 28, 1365058985170973221137866917342638030311955274769812045698917845714698849708812886846703446974303123916841328102400⟩, ⟨16, 50, 13809203295691044601401492290422836776492246590324121829961931584630646807933429832240177306231107282515741028726400⟩, ⟨17, 17, 13257705227826489918740249493434906752378506796766472872407767228443388197907231041790567301181099457704952646675200⟩, ⟨17, 19, 7933535763900666137289797040133352821978669847915435098551680656259479229161284409610901757577861658041608256688000⟩, ⟨17, 25, 6225292251848628017086035979724508074820347329034087882026871533987227941858355951415751162279512879519856569718400⟩, ⟨17, 27, 2392320354998476291036247173717322817999544258758415159915012044558053499308260610838018014835226447212751674432000⟩, ⟨17, 47, 8434842087474371844045923937012718575360440056040331148050029673520676474320127390366197418617335720918989699020800⟩, ⟨17, 49, 3622656537569121240712031434486231695827881306119885813585589667473623870381080353554712993893342905779309678425600⟩, ⟨17, 50, 35320901241298932096942306486240759034321842734668886682459499257867832736215533447158451690460093331348269364649600⟩, ⟨17, 52, 5054263298191712018878269138414927137577134775966386371332335521672368222161838953848706270266087614790344760982400⟩, ⟨19, 19, 739815406011647291078983080202529363375981146447283682756482629578320853242096750838148299919870297185631016016000⟩, ⟨19, 23, 4100270459188930757522324136047849307466880582797383196968764424628106619461173036983568189605649308780064437024000⟩, ⟨19, 26, 20316363349646362492969915823868715661602176208623499161538719728168939449823198308365559034357666086713500673310080⟩, ⟨19, 48, 10198169087415806773313797843988938579693884568954757689611807459585820291223861455726325140363058122528373217035520⟩, ⟨19, 50, 3964286805985449762779178702675123165877472644481824412461699072823984602461321475503859978760499926640776224049280⟩, ⟨20, 50, 11647262007417000268103217344598175161586153269094749156469948175075081397213589741370676079203596667999757280054400⟩, ⟨20, 52, 1259319059536973809907959993567157792395176056753899185622494880161671455790367066876617123089409100099004510454400⟩, ⟨21, 22, 1365058985170973221137866917342638030311955274769812045698917845714698849708812886846703446974303123916841328102400⟩, ⟨21, 27, 6353037850863693875937176562643093230038177274697571663054137318117023065190474337028500110462903094797242395401600⟩, ⟨21, 52, 5914983461461543652597993909179074479431887539298617387014748679547244716591118041390171335722982136828657549104000⟩, ⟨22, 22, 50092913701581847105227741966338054408608114257543989828094796344208709019216823326869881118445384203938179415852800⟩, ⟨22, 25, 25924635846979023878845474953042095573268275596920432853471876057858120822414606280125914862549235169483184886233200⟩, ⟨22, 26, 47492015056694140363176209536214291833110277483751529823330292948588296636005752190300362866683827471137661369232000⟩, ⟨22, 36, 13942461016302210038266699928779246987232306342632455269391907601789933974821921097562546719918457893953264222888000⟩, ⟨22, 50, 13239427506778716180915456246515947161459325255297574660091914045787139445971016553151762347160409816301894808704000⟩, ⟨22, 51, 15244473753470059325077218984427610835622529426909114868730111433068197558597841025363185315343084597730274253721600⟩, ⟨23, 23, 9817512779713182798105176097534004078505339777870348858447467923294507322709855691686675182510328971931702874604800⟩, ⟨23, 48, 3440208771838552974959293009246680099531649534350690112447658427414834283442650263153364018248079265787701976835200⟩, ⟨23, 50, 11427757315046187979660926422888706213219679631349980571763237911084539694521751127047740343251091692790313550803200⟩, ⟨25, 25, 5839418992120274334867541813076840463001142008737529306600926340001767301532144015955342523167852252310932347993600⟩, ⟨25, 28, 3637190766405908086211377598716868533123078422694087963289042384293979432549108760188834209515783599483539606924800⟩, ⟨25, 47, 1612826540698581374289603035901404522115152636286250533445639235519079120375138513568879072623748553942843349984000⟩, ⟨26, 26, 13735906038282918037699785855760295180014049952371233709845360822504157175194929673894953435178925184413215864030400⟩, ⟨26, 28, 5901352223854883305085833923215534225487517757315048556822451316335119378972636452488202216595390079229381630472320⟩, ⟨26, 36, 4144683446754613566501289349126897578495535382146832608773455103115374312051081294250701616804472589494123162067200⟩, ⟨26, 50, 10224802783577444870843904765357396198170886381658158996847455756644805768915156206450147156026237356525773520176640⟩, ⟨26, 52, 4976981307627587497795009409354293238203657812834612828337008936710820511790179226774630006195843925570397559740800⟩, ⟨27, 36, 3159103530788856008670525721054227978267041928166552059536024360530832089898270184300530440559752804532464527916800⟩, ⟨27, 46, 4248218362355541661144263666729988200004345346094195992735678604898192940781937012544830959333688201364912122896000⟩, ⟨28, 50, 913190429137922528822146428083786937175449304312769000100522603158171114140383136214622943058986715861266428633600⟩, ⟨28, 51, 4988004393544278352067047408419144329468650876789553919393638593041399579438048739901331096130998966554455279372800⟩, ⟨30, 51, 4144683446754613566501289349126897578495535382146832608773455103115374312051081294250701616804472589494123162067200⟩, ⟨32, 52, 4976981307627587497795009409354293238203657812834612828337008936710820511790179226774630006195843925570397559740800⟩, ⟨34, 52, 155207977833705288561579501195031583954961016410974392201642495169538499154744968066609643335355086829527862870400⟩, ⟨36, 36, 15751755729908056179751290264626140547729422470978616131426761898844357716264492731838581413720542190999455734860800⟩, ⟨36, 41, 6638571484121017362031723615947018888572605674426961675092256900463698752648237131194810501088439283626033600297600⟩, ⟨36, 48, 12573305840685304285292593949473373644401575504991850292397634357903491834347709920932057689881649385105514207827200⟩, ⟨36, 52, 9559611232267197790736582071847235309816456557362053689101516495099554027024942268650969350317845998291095750713600⟩, ⟨37, 37, 4832737621846136608028406332497863016214367313085585891631456792001462629178530230815397229549862682683602649543680⟩, ⟨38, 47, 32826487311828668530774064502749180006474254970921083950647387728357392571228560746087939565427600864445142997089600⟩, ⟨41, 47, 1278659800460751185455833380084879382060546257907618370733136550472883460596425047217301730214117153979227428809600⟩, ⟨44, 51, 15069188114233630172284640916251700806968009654294400864525610292860091167369606820570987290060852459649713114940800⟩, ⟨46, 50, 16453965183667523727138612738878940162631671144359887730168117734377771315869544733040244574295602959420778013803200⟩, ⟨46, 52, 6693639490736853459995834731741057549651516728059078356066774817057863395018848978141703196838461003571922451507200⟩, ⟨47, 49, 618734506228960271968458822331544827928560808665370887830872109121808881765537372697970875458510143442036750632000⟩, ⟨47, 51, 2921277546272844008017784746982318416372483233694419199301161592755986166153164420441676455601962606352112503843200⟩, ⟨50, 51, 8709263319772339421163856393867584419421824235945752880606451871803027250025747973271946992168242191291354089913600⟩, ⟨50, 52, 175913417779503752884095443190099831547671931086931488279769829103575118572400380028537290525237035446060395270400⟩, ⟨51, 51, 4252086239468460211973833557777086823555183900278803758434679222747872630864591279931062975381639966039902938182400⟩, ⟨51, 52, 13633289877911540848517396847232736944944574659237190341682161755527071689361029452211640015705870247069680633456000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨7136, 0⟩, 10202554002711749410638747693506843043676030672018504781267776045011126390578870593793357696226147001927501172318400, leaf75_low0, leaf75_high0⟩, ⟨⟨7104, 0⟩, 638879350617810141288362132826060240930886044296336451620714456860658473264880449948602485357159310902940272745600, leaf75_low1, leaf75_high1⟩, ⟨⟨2424, 10⟩, 5663048980695589015542894168602928714567196032995157757567824198751713923106681532219849223275521786556325838679200, leaf75_low2, leaf75_high2⟩, ⟨⟨13831, 7⟩, 6134162120337629663894742302932568795876622547757621776785683344503657225897375556649366960247971390878410926073600, leaf75_low3, leaf75_high3⟩, ⟨⟨4289, 8⟩, 7431680954816653920975144254908460282365983095618193498505929323620746309816447499864552841229753741393508698689280, leaf75_low4, leaf75_high4⟩, ⟨⟨4801, 8⟩, 12117476021687649749269901721697903905027500260097885931343943686317866752739937960052345628617057866612262937452800, leaf75_low5, leaf75_high5⟩, ⟨⟨3384, 6⟩, 1500943375044159918026797792185727619008157776252485802731446712392838366825936023968653852188425599621311667261600, leaf75_low6, leaf75_high6⟩, ⟨⟨2544, 3⟩, 2416368810923068304014203166248931508107183656542792945815728396000731314589265115407698614774931341341801324771840, leaf75_low7, leaf75_high7⟩, ⟨⟨13831, 3⟩, 11538161072157651151667820118838647951211801959991836316270103090903492027163740926071760885550297154907101325785536, leaf75_low8, leaf75_high8⟩, ⟨⟨2392, 10⟩, 9737268348697513152181821398358698897403382548453176637186358098291619337348902643370113153805279485174776653916800, leaf75_low9, leaf75_high9⟩, ⟨⟨11838, 0⟩, 5930639331665577515036632106457298663331128267276909839982860504009239078123865417512957562583456531235482780003200, leaf75_low10, leaf75_high10⟩, ⟨⟨11576, 6⟩, 8218063441707728740504145383788210791461397407401592817856198782694794891142265616860228550961750110332693251984000, leaf75_low11, leaf75_high11⟩, ⟨⟨11806, 0⟩, 886187486340833421787082958436148076129938706604595723215829730484139172593221269283545382914769366736336507356800, leaf75_low12, leaf75_high12⟩] }

def tree75 : ProofTree 39 := .leaf leaf75_data

theorem checked75 : CheckTree geSystem74 graph tree75 := by decide +kernel

def leaf76_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf76_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf76_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf76_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf76_low2 : Dual 39 := { den := 3, massCoeff := 1, terms := 7, row := tab [12, 14, 33, 34, 35, 36, 38], coeff := tab [4, 1, 2, 1, 1, 4, 1] }

def leaf76_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 36, 38], coeff := tab [1, 1, 1] }

def leaf76_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [12], coeff := tab [1] }

def leaf76_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 36, 38], coeff := tab [1, 1, 1] }

def leaf76_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 36, 38], coeff := tab [1, 1, 1] }

def leaf76_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf76_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [33, 36, 38], coeff := tab [1, 1, 1] }

def leaf76_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [12], coeff := tab [1] }

def leaf76_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [32, 36, 38], coeff := tab [1, 1, 1] }

def leaf76_high6 : Dual 39 := { den := 3, massCoeff := 5, terms := 8, row := tab [0, 3, 8, 13, 27, 28, 30, 33], coeff := tab [1, 1, 1, 3, 1, 1, 1, 1] }

def leaf76_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf76_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf76_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf76_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf76_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf76_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf76_low10 : Dual 39 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 3, 8, 28, 30, 33, 37], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf76_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf76_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf76_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf76_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf76_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf76_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf76_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf76_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 34, 36], coeff := tab [1, 1, 1] }

def leaf76_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf76_data : Leaf 39 := {
  den := 2571479
  productCount := 72
  products := tab [⟨1, 14, 82902⟩, ⟨1, 22, 53842⟩, ⟨1, 23, 92600⟩, ⟨1, 26, 106650⟩, ⟨1, 36, 92600⟩, ⟨1, 42, 340376⟩, ⟨1, 46, 200016⟩, ⟨2, 17, 110984⟩, ⟨2, 22, 271476⟩, ⟨4, 15, 402472⟩, ⟨4, 21, 582976⟩, ⟨5, 15, 494894⟩, ⟨5, 17, 419122⟩, ⟨5, 20, 914892⟩, ⟨5, 22, 203720⟩, ⟨5, 28, 451360⟩, ⟨9, 51, 36614⟩, ⟨10, 17, 315714⟩, ⟨10, 28, 3568⟩, ⟨10, 51, 334546⟩, ⟨11, 23, 370896⟩, ⟨12, 22, 301940⟩, ⟨12, 30, 461824⟩, ⟨12, 36, 301940⟩, ⟨12, 47, 73156⟩, ⟨14, 15, 419678⟩, ⟨14, 22, 241002⟩, ⟨14, 23, 24054⟩, ⟨14, 26, 106650⟩, ⟨14, 27, 402472⟩, ⟨14, 28, 28082⟩, ⟨14, 38, 179714⟩, ⟨14, 48, 119296⟩, ⟨15, 15, 66106⟩, ⟨15, 17, 24054⟩, ⟨15, 21, 314568⟩, ⟨15, 22, 1046902⟩, ⟨15, 30, 258704⟩, ⟨15, 34, 121938⟩, ⟨15, 36, 64360⟩, ⟨16, 50, 393976⟩, ⟨17, 17, 219038⟩, ⟨17, 41, 82902⟩, ⟨17, 50, 396220⟩, ⟨19, 48, 110984⟩, ⟨19, 50, 7522⟩, ⟨21, 27, 221968⟩, ⟨22, 22, 859698⟩, ⟨22, 25, 257684⟩, ⟨22, 26, 1323250⟩, ⟨22, 30, 323904⟩, ⟨22, 38, 595380⟩, ⟨22, 50, 510240⟩, ⟨23, 44, 323064⟩, ⟨25, 50, 313624⟩, ⟨25, 51, 584502⟩, ⟨26, 26, 781566⟩, ⟨26, 47, 335434⟩, ⟨27, 27, 201236⟩, ⟨27, 47, 58088⟩, ⟨27, 51, 402472⟩, ⟨28, 35, 106650⟩, ⟨28, 50, 194916⟩, ⟨28, 51, 4334⟩, ⟨34, 47, 115140⟩, ⟨34, 50, 241106⟩, ⟨38, 46, 102132⟩, ⟨38, 47, 220932⟩, ⟨46, 46, 344384⟩, ⟨46, 50, 407694⟩, ⟨50, 50, 674⟩, ⟨50, 52, 8496⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 7⟩, 327855, leaf76_low0, leaf76_high0⟩, ⟨⟨13831, 3⟩, 109519, leaf76_low1, leaf76_high1⟩, ⟨⟨9735, 3⟩, 276196, leaf76_low2, leaf76_high2⟩, ⟨⟨9223, 3⟩, 70163, leaf76_low3, leaf76_high3⟩, ⟨⟨7152, 0⟩, 86096, leaf76_low4, leaf76_high4⟩, ⟨⟨7152, 3⟩, 44424, leaf76_low5, leaf76_high5⟩, ⟨⟨7120, 0⟩, 115140, leaf76_low6, leaf76_high6⟩, ⟨⟨7136, 0⟩, 224178, leaf76_low7, leaf76_high7⟩, ⟨⟨4801, 8⟩, 46704, leaf76_low8, leaf76_high8⟩, ⟨⟨4289, 8⟩, 107320, leaf76_low9, leaf76_high9⟩, ⟨⟨4321, 8⟩, 202128, leaf76_low10, leaf76_high10⟩, ⟨⟨11326, 8⟩, 402472, leaf76_low11, leaf76_high11⟩, ⟨⟨2424, 10⟩, 327202, leaf76_low12, leaf76_high12⟩, ⟨⟨2424, 7⟩, 59890, leaf76_low13, leaf76_high13⟩, ⟨⟨3384, 6⟩, 172192, leaf76_low14, leaf76_high14⟩] }

def tree76 : ProofTree 39 := .leaf leaf76_data

theorem checked76 : CheckTree leSystem74 graph tree76 := by decide +kernel

def tree74 : ProofTree 38 := .split normal74 beta74 tree75 tree76

theorem checked74 : CheckTree leSystem70 graph tree74 := ⟨checked75, checked76⟩

def tree70 : ProofTree 37 := .split normal70 beta70 tree71 tree74

theorem checked70 : CheckTree geSystem69 graph tree70 := ⟨checked71, checked74⟩

def normal77 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1]

def beta77 : ℤ := 20

def geSystem77 : LinearSystem 38 := leSystem69.append normal77 beta77

def leSystem77 : LinearSystem 38 := leSystem69.append (fun i => -normal77 i) (-beta77)

def normal78 : IVec := tab [1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]

def beta78 : ℤ := 20

def geSystem78 : LinearSystem 39 := geSystem77.append normal78 beta78

def leSystem78 : LinearSystem 39 := geSystem77.append (fun i => -normal78 i) (-beta78)

def normal79 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta79 : ℤ := 20

def geSystem79 : LinearSystem 40 := geSystem78.append normal79 beta79

def leSystem79 : LinearSystem 40 := geSystem78.append (fun i => -normal79 i) (-beta79)

def leaf80_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 36, 37], coeff := tab [1, 1, 1] }

def leaf80_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf80_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf80_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf80_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf80_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf80_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf80_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf80_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf80_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf80_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf80_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf80_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf80_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf80_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf80_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [31, 36, 37], coeff := tab [1, 1, 1] }

def leaf80_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 34, 37], coeff := tab [1, 1, 1] }

def leaf80_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf80_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf80_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf80_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf80_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf80_low11 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf80_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf80_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf80_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf80_low13 : Dual 40 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 3, 8, 27, 28, 30, 33], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf80_high13 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf80_low14 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf80_high14 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf80_data : Leaf 40 := {
  den := 38810405
  productCount := 75
  products := tab [⟨1, 16, 1838962⟩, ⟨1, 26, 3287986⟩, ⟨1, 42, 8982958⟩, ⟨1, 51, 6092850⟩, ⟨3, 51, 512522⟩, ⟨4, 15, 2605214⟩, ⟨4, 20, 20804⟩, ⟨4, 23, 2243784⟩, ⟨4, 36, 2264588⟩, ⟨4, 42, 1530812⟩, ⟨4, 51, 961860⟩, ⟨5, 17, 7229266⟩, ⟨5, 22, 3633354⟩, ⟨5, 41, 3401198⟩, ⟨5, 51, 5606438⟩, ⟨9, 22, 203642⟩, ⟨9, 41, 2734646⟩, ⟨10, 17, 8725158⟩, ⟨10, 22, 3127096⟩, ⟨10, 41, 6375090⟩, ⟨10, 51, 13844128⟩, ⟨11, 48, 2991478⟩, ⟨12, 22, 15270316⟩, ⟨12, 26, 2888086⟩, ⟨12, 49, 4756746⟩, ⟨12, 53, 1796262⟩, ⟨14, 23, 203642⟩, ⟨14, 27, 3247994⟩, ⟨15, 15, 4868518⟩, ⟨15, 21, 2329348⟩, ⟨15, 22, 6536250⟩, ⟨15, 27, 6516398⟩, ⟨15, 36, 6549398⟩, ⟨15, 48, 6345756⟩, ⟨17, 17, 6491000⟩, ⟨17, 19, 3605880⟩, ⟨17, 26, 598340⟩, ⟨17, 36, 9209950⟩, ⟨17, 41, 3605880⟩, ⟨17, 51, 2212434⟩, ⟨18, 47, 7453972⟩, ⟨19, 23, 3809522⟩, ⟨19, 38, 3253818⟩, ⟨19, 48, 2146610⟩, ⟨21, 27, 3795400⟩, ⟨22, 22, 6769082⟩, ⟨22, 53, 3437514⟩, ⟨25, 25, 3645884⟩, ⟨25, 34, 2006582⟩, ⟨25, 42, 2416076⟩, ⟨26, 28, 2804864⟩, ⟨26, 42, 1273992⟩, ⟨26, 45, 557828⟩, ⟨27, 27, 3795400⟩, ⟨27, 39, 3795400⟩, ⟨27, 41, 3247994⟩, ⟨27, 51, 3831538⟩, ⟨28, 28, 4816318⟩, ⟨28, 40, 357886⟩, ⟨28, 44, 4098062⟩, ⟨28, 52, 3247994⟩, ⟨28, 53, 1108166⟩, ⟨34, 44, 73690⟩, ⟨34, 47, 1294822⟩, ⟨38, 44, 2293076⟩, ⟨39, 44, 6449188⟩, ⟨41, 51, 1504330⟩, ⟨44, 49, 2089434⟩, ⟨44, 52, 1141612⟩, ⟨46, 46, 4380916⟩, ⟨46, 50, 2789220⟩, ⟨47, 48, 203642⟩, ⟨47, 52, 2535022⟩, ⟨51, 51, 557828⟩, ⟨51, 52, 2037092⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 3⟩, 556961, leaf80_low0, leaf80_high0⟩, ⟨⟨13831, 7⟩, 4651839, leaf80_low1, leaf80_high1⟩, ⟨⟨6608, 3⟩, 615158, leaf80_low2, leaf80_high2⟩, ⟨⟨9767, 3⟩, 2372913, leaf80_low3, leaf80_high3⟩, ⟨⟨12935, 10⟩, 1774548, leaf80_low4, leaf80_high4⟩, ⟨⟨2544, 3⟩, 2688539, leaf80_low5, leaf80_high5⟩, ⟨⟨9246, 0⟩, 4384847, leaf80_low6, leaf80_high6⟩, ⟨⟨9278, 0⟩, 56331, leaf80_low7, leaf80_high7⟩, ⟨⟨3384, 6⟩, 4013400, leaf80_low8, leaf80_high8⟩, ⟨⟨7136, 0⟩, 1391424, leaf80_low9, leaf80_high9⟩, ⟨⟨4803, 2⟩, 1341596, leaf80_low10, leaf80_high10⟩, ⟨⟨11576, 2⟩, 6202535, leaf80_low11, leaf80_high11⟩, ⟨⟨4801, 8⟩, 5008392, leaf80_low12, leaf80_high12⟩, ⟨⟨4833, 8⟩, 1897846, leaf80_low13, leaf80_high13⟩, ⟨⟨4803, 8⟩, 1854076, leaf80_low14, leaf80_high14⟩] }

def tree80 : ProofTree 40 := .leaf leaf80_data

theorem checked80 : CheckTree geSystem79 graph tree80 := by decide +kernel

def leaf81_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 36, 37], coeff := tab [1, 1, 1] }

def leaf81_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf81_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf81_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf81_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf81_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf81_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf81_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf81_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf81_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf81_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf81_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf81_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf81_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf81_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf81_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf81_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf81_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf81_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf81_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 36, 37], coeff := tab [1, 1, 1] }

def leaf81_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 36, 37], coeff := tab [1, 1, 1] }

def leaf81_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf81_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf81_high11 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf81_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf81_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf81_data : Leaf 40 := {
  den := 5327227791046618897617005119334925781295521510044205317675276719191440375583941385806997690688562554400087673995360
  productCount := 82
  products := tab [⟨2, 48, 11419643142935497590854532403545898706452503815137182076030773763751941286039204118310761616379519311686987168000⟩, ⟨9, 41, 902197855240061307651664731381753199014209303427350033934157057875773329102282767298640130442435168846302982188000⟩, ⟨10, 17, 1945773557434323374084272534482903049275494971863241241710073276458861357530286305967279930093006075059942872088000⟩, ⟨10, 41, 912370420000841418728634788013643793376383748775244621071017285238795184920294275238624797485190595490109135134400⟩, ⟨10, 51, 2525217438265017997685654148262429015479689218163243718614911444024797145901832676458551191345185188630342633952000⟩, ⟨11, 42, 333980549945471723734996918131042000555154855925438049071500219535670212955986240485827531281093310681419065104000⟩, ⟨11, 47, 697361082374362663609936597201961794084114742087537189651053344394949013716487187524454950771904775456804335824000⟩, ⟨12, 22, 352363843099310726392247446871071236599826781116511469584790360635231565007062819002607900614822533380287882644000⟩, ⟨12, 41, 606299813081799816785030567259105365017708797504824928419032839527282575811277105097295851879351755169151121144000⟩, ⟨12, 47, 727478376263475567722374650299288090568661352570559832280173786964248845738235728640724250679858311315206306304000⟩, ⟨12, 49, 2061335342657087158842520673762190760458560785397434752490778606351740985707294305660738203256511055439701867520000⟩, ⟨14, 19, 697105566430585104550605474420980777821272270453442860284227516678534296292278491787640700835742659888627367728000⟩, ⟨14, 41, 15220752931941170360381826760726176418743122942175701252766731316543658885535110631977057982974416454005655753920⟩, ⟨14, 44, 2269776025940624692843357846082003197603369319361688636981588684279758113105810857112460508633041402204676923216000⟩, ⟨14, 49, 60623198021956297310197887524940674214055112714213319356681148913687403811519644053393687556654859276267192192000⟩, ⟨14, 53, 1353506693947863032046983291751871714109730476616927179806292393946716246172991922648122745717268955030470365088000⟩, ⟨15, 48, 75853697525008023154148205653126070871063756174041008433832012585184718432842008078308448874626062284475064272000⟩, ⟨16, 16, 299218546073953624375347585549517895456569101891890162292826160793286686240971062533910225766622614211454796484000⟩, ⟨16, 26, 841146872554643625178995689408551854720014688909709806073950941177412727884835061240837414848586172458207291664000⟩, ⟨16, 27, 773041394966097295905827794472212745557616023246147603058499603143069110590269025788109254024883611701864535136000⟩, ⟨16, 53, 984917975728777469183032405814099362745022306830266265947673573956119295606383308003826990011674445721407857008000⟩, ⟨17, 17, 7610376465970585180190913380363088209371561471087850626383365658271829442767555315988528991487208227002827876960⟩, ⟨17, 19, 697105566430585104550605474420980777821272270453442860284227516678534296292278491787640700835742659888627367728000⟩, ⟨17, 26, 697105566430585104550605474420980777821272270453442860284227516678534296292278491787640700835742659888627367728000⟩, ⟨17, 36, 691975511407645734355437141879988981314745180022400653039483959319733958230288392610344895845189217793317623688000⟩, ⟨17, 44, 2269776025940624692843357846082003197603369319361688636981588684279758113105810857112460508633041402204676923216000⟩, ⟨17, 47, 942177185621812942142643656511066622945338767247074399861345599676958719443454368871968299937837844962829434684800⟩, ⟨17, 49, 862122036297736519649108050111360526924228795656058803782665239456137014737942907551677635371528015944442486214400⟩, ⟨17, 51, 1008676880807212480231652805175107722988135528310850043338112749945551997573160109341336779030447439610692266232000⟩, ⟨19, 19, 349079946159904334475993462745999202766045982007163518760034721077425794953155671189217426675054280497850509456000⟩, ⟨19, 48, 1557918249167472475550582377644973917121078684497611480910242104634178447812985858223719680732704509996526320048000⟩, ⟨20, 51, 311580320361420534481425412291612883892958365506735111237093572599716840238842849598959746156466299736064422352000⟩, ⟨21, 21, 1175371727941524493610690605833400344491297338537776317374019292676915844480545826126113977030506520860906613888000⟩, ⟨21, 27, 523810430398393833531968724296957326544611657738054990811742113299462737797181108569084945229977302653541918728000⟩, ⟨21, 41, 1137126108434156000403687574944290670352413130544174317396220871320046960724000826645116556942784670399516972560000⟩, ⟨22, 22, 1586172176833964194732554544400705336164393061055913825688680125929253182792715858860242637964771631654088799504000⟩, ⟨22, 25, 1970848613945297283210875550295822170812590470651674321406454559485193499192046275777298427167651457889745784280000⟩, ⟨22, 26, 1737030890156110719216991444448397495763104061625243580144406824182916003655564546681493948420444826890157390816000⟩, ⟨22, 40, 15220752931941170360381826760726176418743122942175701252766731316543658885535110631977057982974416454005655753920⟩, ⟨22, 41, 2881591004065164186718408541363834568543132148935814216982351949035337758191370838561862783918057695304046304528000⟩, ⟨22, 44, 1045788309669447862848382224583451215348206182016937862920801421832991327789702651643390141615440190925388595844000⟩, ⟨22, 51, 1425448267760492607202600250151953038166656581940379157197723788039372041483744621095438011522000701490036491120000⟩, ⟨25, 26, 628979235649089508631163145210688148967739069703503933701093905925149410117819419675617244019157459906137116128000⟩, ⟨25, 40, 697105566430585104550605474420980777821272270453442860284227516678534296292278491787640700835742659888627367728000⟩, ⟨25, 53, 1104064807803886706208896946800126386886180095635734615220508653255516819500026994312718645310884908130308325072000⟩, ⟨26, 27, 841146872554643625178995689408551854720014688909709806073950941177412727884835061240837414848586172458207291664000⟩, ⟨26, 41, 728595544433063128263392950624459066581042918812851063520538914708439799227657604852187766680569313384462562288000⟩, ⟨26, 47, 7765690271398556306317258551390906336093430072538623088146291488032479023232199302029111215803273701023293752000⟩, ⟨26, 51, 1158531287291804695646163207902856736705447740673038970819326482179298943053276543456246327886249728237047589448000⟩, ⟨26, 53, 957242664860362667195888323623794688835016716285268711599782711704503547098106567089182162210500409802699443898875⟩, ⟨27, 27, 473819111703457106170540039787028809189239043512440700056079736897212458095383852606016588652689166056185677916500⟩, ⟨27, 44, 235273468033160046580034546143716922561013572292305792235195531391368859744864486109424555572790664431002249824000⟩, ⟨27, 51, 529549058268330976752846855492461406218697120254621812969021467275375806156788143259639194238672540646320031200000⟩, ⟨28, 51, 311580320361420534481425412291612883892958365506735111237093572599716840238842849598959746156466299736064422352000⟩, ⟨29, 53, 11419643142935497590854532403545898706452503815137182076030773763751941286039204118310761616379519311686987168000⟩, ⟨33, 53, 645728912264170863773774468636868090492132488455938841026467389186700679992398632871753975035278273806300547136000⟩, ⟨34, 53, 657686855083877731621436958796810092167912719723641412156587155653121062955220829776786456054450093691602409120000⟩, ⟨35, 48, 5327263526179409626133639366254161746560093029761495438468355960790280609937288721191970294041045758901979513872⟩, ⟨38, 47, 599017637876245460209929463971607392791614658518908782436471809684064536349770096086053631263985655048948221200000⟩, ⟨38, 51, 150437674327325521003773869146712208789902959312201698428508390919326861077963302757912782389863418440753574312000⟩, ⟨41, 41, 1448401205881940413284532227282284965079160205825988461128368664931651988695617118841071223096638599742659723648000⟩, ⟨41, 46, 535974684036343041653689326482888224501472774335760211797121178981948963804666243290655547876080823304162573042000⟩, ⟨41, 51, 1630794956993696824326624295792090330579620315233110848510721212486820594878761853426113355318687477214891687920000⟩, ⟨41, 53, 468889578656300104951317144643791542910379344082931199780353705986843362274437925619229622911353974537501908432000⟩, ⟨42, 42, 352363843099310726392247446871071236599826781116511469584790360635231565007062819002607900614822533380287882644000⟩, ⟨42, 48, 5327263526179409626133639366254161746560093029761495438468355960790280609937288721191970294041045758901979513872⟩, ⟨42, 53, 445652675935214447488657089841081741990226572631270532175602493502404426828730716702030976978980661941607037840000⟩, ⟨44, 48, 587130156070329271232120011043178594919160910256828112025329423383357519194301790303260628969134466855728783632000⟩, ⟨44, 49, 693424797829138029847973719161182210812574092716888869056831457706172889310018986436144893645838600848811383004000⟩, ⟨44, 50, 97484908444617829541735058370635898483876836927820691554318677431038504164622075629992997845745724328669162256000⟩, ⟨44, 52, 235273468033160046580034546143716922561013572292305792235195531391368859744864486109424555572790664431002249824000⟩, ⟨46, 48, 109753448241414144436984646214428055000445656714579145325021596656535099729294379358947090051558787425872795056000⟩, ⟨46, 53, 923802923614926524763058849639450013854351392444189960428038605917389701145194575929243403590932790561036909920000⟩, ⟨47, 47, 708777550693397847253831847012356283877093922414619564774759805942054501751313091660734245129924543029877102704000⟩, ⟨47, 49, 780815132215485194682789137881327241439680995006622512291099990095041128899332338553085043097492153851537537896000⟩, ⟨47, 51, 2157878896680267190332613414178900960631936417118580430771992287915050373645484038963836068472322332719789170176000⟩, ⟨47, 53, 34413847068342439445307747844019132729716363241353329705867932563244706782540624813901616886570063042002451640000⟩, ⟨48, 50, 462022855095717523422891193393922043722688751595609328434837704878000683647649218920722785028526964635388499232000⟩, ⟨49, 49, 11419643142935497590854532403545898706452503815137182076030773763751941286039204118310761616379519311686987168000⟩, ⟨51, 51, 1158531287291804695646163207902856736705447740673038970819326482179298943053276543456246327886249728237047589448000⟩, ⟨51, 52, 529549058268330976752846855492461406218697120254621812969021467275375806156788143259639194238672540646320031200000⟩, ⟨53, 53, 5327263526179409626133639366254161746560093029761495438468355960790280609937288721191970294041045758901979513872⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 7⟩, 875253407144800317721798568863243004174170102836011888784690394821783860084483454982566999336917470656881310336000, leaf81_low0, leaf81_high0⟩, ⟨⟨13831, 3⟩, 126971047774224270881941663651653596032002217289652222885774287148369382413013099054316390427921297880565314838400, leaf81_low1, leaf81_high1⟩, ⟨⟨12935, 10⟩, 809304046012506182141246098413242861203081979447542817348437557465190122158614658234178378003285712635551460072000, leaf81_low2, leaf81_high2⟩, ⟨⟨6608, 3⟩, 121592320141042159797629429186970881519203264587994189751060906380377303507841112038618437524474653555537335552000, leaf81_low3, leaf81_high3⟩, ⟨⟨9767, 3⟩, 367397484564097215595423404569252534245523657224930719894369376606226248961192325599446227175244535096688242336000, leaf81_low4, leaf81_high4⟩, ⟨⟨4801, 8⟩, 226105387757097095933208296083251171437850739358407156291099994195032613879325918808354846848532998048634741272000, leaf81_low5, leaf81_high5⟩, ⟨⟨5088, 0⟩, 1243499178524636729707586907772854731292541609068996282719404043897996534945574025105817999670058426481098666368000, leaf81_low6, leaf81_high6⟩, ⟨⟨4801, 1⟩, 153727915294855327724167173720985799567771829937623619756023590433459817822829641233064625577211087382299075872000, leaf81_low7, leaf81_high7⟩, ⟨⟨4739, 6⟩, 596014489088123106960741659200292606016527132510801681120450436212984105148693201794257345469413424006334501552000, leaf81_low8, leaf81_high8⟩, ⟨⟨2544, 3⟩, 53007597275417011205309844440339917876219831141905427248441352843684384178480484787979803920806425461711238944000, leaf81_low9, leaf81_high9⟩, ⟨⟨9246, 0⟩, 7610376465970585180190913380363088209371561471087850626383365658271829442767555315988528991487208227002827876960, leaf81_low10, leaf81_high10⟩, ⟨⟨11326, 8⟩, 79694391070578049642965836319107137750611288132220300000101987905953564935770717348096218437898267969764940944000, leaf81_low11, leaf81_high11⟩, ⟨⟨11580, 1⟩, 667050149933270845124795323733368451970646297037031161249039425622110608105355191504311889305311046998018018032000, leaf81_low12, leaf81_high12⟩] }

def tree81 : ProofTree 40 := .leaf leaf81_data

theorem checked81 : CheckTree leSystem79 graph tree81 := by decide +kernel

def tree79 : ProofTree 39 := .split normal79 beta79 tree80 tree81

theorem checked79 : CheckTree geSystem78 graph tree79 := ⟨checked80, checked81⟩

def leaf82_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf82_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf82_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [31, 36, 37], coeff := tab [1, 1, 1] }

def leaf82_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf82_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf82_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf82_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_low4 : Dual 39 := { den := 3, massCoeff := 1, terms := 10, row := tab [2, 5, 14, 29, 33, 34, 35, 36, 37, 38], coeff := tab [1, 3, 1, 1, 1, 1, 1, 1, 3, 1] }

def leaf82_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf82_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf82_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf82_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [29, 30, 36], coeff := tab [1, 1, 1] }

def leaf82_low7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf82_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 2, row := tab [21, 25], coeff := tab [1, 1] }

def leaf82_low8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf82_low9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf82_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf82_low10 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf82_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 36, 37], coeff := tab [1, 1, 1] }

def leaf82_low11 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf82_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf82_low12 : Dual 39 := { den := 4, massCoeff := -1, terms := 9, row := tab [0, 1, 3, 9, 20, 22, 24, 36, 37], coeff := tab [2, 1, 1, 1, 1, 2, 1, 4, 5] }

def leaf82_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf82_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf82_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 36, 37], coeff := tab [1, 1, 1] }

def leaf82_data : Leaf 39 := {
  den := 13668585175886253679452369610978274106227244724443982051249017926614129525433988359340324960039875545050188517036316500
  productCount := 87
  products := tab [⟨0, 52, 827384860221286582014380244414124197953005016654213260839206990757492854358309990098339394473548023744021884930100000⟩, ⟨1, 46, 797938903898600361171230625337245312983693746223665476464259213313453216774012082126407142726446184888180587144263360⟩, ⟨1, 51, 594278169167637144994676592944405728268854038049026220394073890752773128434751349409763773769696232706575719088924000⟩, ⟨2, 52, 3446139978147742877632019789680449081491060101661067062738439814081945025229280487937072081888295151134165713810276000⟩, ⟨5, 15, 5660649631566483108383636637844187896540700584648805311430420999796616768827985075690982208735591388306069728291468000⟩, ⟨5, 39, 3855594318345410008913439352143358320283016024891485721215656271565968551185924361719762194676919373351795301187331200⟩, ⟨5, 47, 536015603562966836661865162263581637262103642161866787022105862247599292313697295546061443007961307931421236825304000⟩, ⟨9, 51, 1486660160206702663046747775531378615685558559470047736407902379301986024217454268572152557433606971754599323240311500⟩, ⟨10, 41, 3561343846380148654938986220017639568097339264407337626437266678645075647403015000756910417190450349422084767815284000⟩, ⟨10, 48, 2134566074818665178281403982793751283821330055302079744381338896312782221162617379704099014183278988081230634050374000⟩, ⟨10, 51, 4049383803863201941475354458900252985645912398799178664545666278850291317008887101792111295686534794954108969605924000⟩, ⟨11, 37, 443033304985717487445011001462756251206432602195012344375414029000566762014382458563581396771886387167807348804588000⟩, ⟨11, 52, 55393709790701739958976946860066187437421045086636689236327049593976826561293945436371091374682931518748699246384000⟩, ⟨12, 46, 2737705615841485993436448280898528892525737011807590599989194595397163984895290457958381567528144058771971795743968000⟩, ⟨12, 51, 289935712836332061648917974133482794700865151896646125707411807306655980842408991681733235081579071108359669010050800⟩, ⟨14, 14, 1094982151477386673236047755508062488274380230327901903322782555613535018414307044354454246144716539268745869150034000⟩, ⟨14, 28, 830676114913879545213553469695771542828840174731511788727628145637854151900508792268896324661509098755600314527612000⟩, ⟨14, 35, 1510320208934326445842824490355948259688800317693657797686596628432462094364561440488902408475471088646546026413840000⟩, ⟨14, 50, 1700578275689661503561749503915562270629380139984771765979931506975276137356053628171019197101463558600465510301120000⟩, ⟨15, 15, 624277788284272673948734786338233902051656765931308794019736274660966002706697931952083579657108782915321127985239875⟩, ⟨15, 17, 3201878842940772065186787919554610310540256673510554531095584852276819640052870253836473105967998707930677575997340800⟩, ⟨15, 19, 2839401992796533718184510041869182728214944597264076659650801661453028737405375508119136527933885646655506529658019200⟩, ⟨15, 21, 1311466748589561716566077342638507310785210936845932064195877349529040912430634641021546920792400001815151107157860000⟩, ⟨15, 22, 4233916744126433238102101836861346044257733790173896848833027139634679275708405299825997352868401590018418524824484000⟩, ⟨15, 27, 307155008783273131120844081746546780903003210677024788068847179490197347280882719919653186442764344994409922225736000⟩, ⟨15, 36, 1565681316249215845919537415546544301281058748582772401954604752269619926002208595237636517377206569559134196912400000⟩, ⟨15, 52, 2247959711858786028643593103413787306931817917788974366718258946518566195077708481761455919575238612998735759725504000⟩, ⟨16, 16, 3146500435279846762172551021574892207685000661861787078513742975900962696592836334351880017657231434680304221695500000⟩, ⟨16, 22, 5681638078146649664141504243708392057677286230753754244860207625367961619833430359558905438059447355448853371337100000⟩, ⟨16, 51, 594879665290276453845885779779369701678033040111828878511881657848676744961507170613619809977965156019031767387597000⟩, ⟨17, 17, 1170498161924102995528188980025859901258820246212584793207112387035158123132535116378899366568490093701073170470726000⟩, ⟨17, 36, 206401981573323639285063850234046955959148969590853066479149824472859123466432096187619297265649530487015392368133000⟩, ⟨17, 49, 639374121713622084271819411327920923865139219730501183064310267078087513440714809396159569492344699429631880724570000⟩, ⟨19, 19, 414193875480474373784168534476403992429807359852351608153445439009508544060584273831047478687970101583370955728644000⟩, ⟨19, 21, 1311466748589561716566077342638507310785210936845932064195877349529040912430634641021546920792400001815151107157860000⟩, ⟨19, 45, 1510320208934326445842824490355948259688800317693657797686596628432462094364561440488902408475471088646546026413840000⟩, ⟨19, 46, 395174768953309734171630183403507890736601919859131381248440291299888253772088057175540196503318413245359024088043000⟩, ⟨20, 47, 2525531386939826486241336261995210536582155333272308384334612494102648036170425531603320971573551705695153258991102400⟩, ⟨20, 48, 1691558634006445619343963429198662050851456355816896733408988223844357545688308813347570697492527619284131549583500800⟩, ⟨20, 51, 649437689841760371712414530853057751666184136608272853005236550225958700576761419410228035644452568118014791357951200⟩, ⟨21, 22, 480797915758741609769562469668589559051685930280870459715808524679379264713542549019959636064930117918385380770436000⟩, ⟨21, 28, 32738677582887794814077991946637920359721300299706833698356166436679717255088098290837285740606020005392195303102400⟩, ⟨21, 41, 480797915758741609769562469668589559051685930280870459715808524679379264713542549019959636064930117918385380770436000⟩, ⟨21, 43, 606641792659335559939087340370433586693310085997341606393950601378697673409122043225500884180993657797558570387584000⟩, ⟨21, 48, 32738677582887794814077991946637920359721300299706833698356166436679717255088098290837285740606020005392195303102400⟩, ⟨21, 49, 158599553585877845657862002125458490772173071335868811982806639620729537440919927637837800383684754087303435579639000⟩, ⟨22, 22, 6116796846184022105663439185941590451739641286659314080630716345151471482176473833980054754325657909018511406976052000⟩, ⟨22, 26, 2776172006847366061798965887039773080866315029559596063768378341464768148169802158693487142128280432167091545754268800⟩, ⟨22, 36, 4329584598945069144749430205687051677774560910721819020034910334839724670511742796068186904296350454120098609053008000⟩, ⟨22, 38, 921295327449939131964122939117128438410168193793131256588823943343801877562382478698230469170037364074393076112442400⟩, ⟨22, 39, 2965251608553396085045752008183346763986120871670244467462166211090799804070091960381362631516149590880951160330065000⟩, ⟨22, 41, 1896759077844060758917200971185935879496156450482657364376507654176590628809628412779947037596841623989085020439756000⟩, ⟨22, 46, 4861516655234065163432127328443587184659911898288628551050764466298631635530555092955332406611125830152063206860419360⟩, ⟨22, 51, 221735307615271333358384545687252195252110081404155785593153873490605964491297722491244420803988629121109364480456000⟩, ⟨22, 52, 2507511843286468960714948357999237119638006426732042289648376524651089495158141485099470887164941298434580282342834000⟩, ⟨23, 23, 324735155074324401044607295928584555619913761612102880690498259957778836920069311880497267308278934934694723389844000⟩, ⟨26, 26, 989252038991591700077784787235692715864463449677940691033152562282648846823597302330422265612552444454473138911532000⟩, ⟨26, 46, 436825087233531221011550938937485860057415390854593500145334725883223959354616198071300588348240632906998440938559600⟩, ⟨26, 47, 72575564022242412397579973297635389823983944469704087092373625596356364357518306388095044938246088596024291357762400⟩, ⟨27, 27, 91836939916163410984619675057478152856776995801529247944436950642645791404250488486615230436974333833714948750584000⟩, ⟨27, 50, 1960407665620731299026263820549673079707614117548182113491207894594805379856470586897547429009197134187429065361072000⟩, ⟨28, 37, 966604933717968925339407673827806886200832203323940990519421842196775740393319321912897541424301496733789456904857600⟩, ⟨28, 42, 1152923805834369217271176438954136722830530852271942128792974651877077136363760493926055939152794825443956349330036500⟩, ⟨28, 49, 125860017411193870486902040862995688307400026474471483140549719036038507863713453374075200706289257387212168867820000⟩, ⟨28, 51, 13668397890855654334877561637721331750183642875127603069063699487313781953999281036424566796703013352251241539045252⟩, ⟨29, 52, 807902891015593561410133317549270513581421593342886068014621561976327280755084162587218061566281850736201248990612000⟩, ⟨30, 36, 498405668948327727128132081817462925697304104838907073236576887382712491140305275361337794796905459253360188716567200⟩, ⟨30, 41, 1896759077844060758917200971185935879496156450482657364376507654176590628809628412779947037596841623989085020439756000⟩, ⟨34, 46, 1184823435262613252646421800254738556234511756763573632871099578674184616615515567227757674588577790584592545470003000⟩, ⟨34, 50, 1036580439694520522750855644483275600102110482593451379135342289161362652596065404878759033965131524068436307193908000⟩, ⟨34, 51, 1890469960755008173649366373603609001671941824660897899782685110210248656645345126881992773199319080552861069066632000⟩, ⟨36, 36, 671981904675957901400884306457011079768442693651670862182001962242413966357705239238446275570127225476786979430049000⟩, ⟨36, 39, 1067305628756990640758701286572698449006783196798377065846283839059766349052840584708215543319378876372263193225196000⟩, ⟨36, 41, 1511513194881351980160235884108204142990292261072562740654753497807211274533885738625149566776004636109931923749080000⟩, ⟨36, 47, 1820743433866325436728530724724605167472868000251519358167959969229415607380767267516218091118037425909640054919724000⟩, ⟨37, 51, 2613328904918313784781621847715273491859010964804271278613436883109050134601120399417024091948249093763759388597331200⟩, ⟨39, 41, 4460488624687627655084089771088449865040845289402328482461627122768428843766940948909543744725601685562905158734233000⟩, ⟨39, 46, 190595189713126654071997871442329327193795816983851038811645211974494967486045751503928222264783054712666714687882000⟩, ⟨40, 52, 864346704780797005099438517283556884523938831331756249812173922563250948859547246676365960348850790764012058739196000⟩, ⟨41, 44, 1877058387008891356849602721784452549962797398581818149309621652440094900049838843953436139372448774965838413601720000⟩, ⟨42, 50, 2323418324479291931349784596917408612971492127318780919856157186970642874263277480923624677540634735221880261614124000⟩, ⟨43, 50, 643868002933981025196116631655782787693711306365364882122785305593515973606964786372624277099065231936464944638740000⟩, ⟨44, 48, 1621095879689497080915565986995663565876961389684297492585582336198263777315769910687058484003478487470496811746940000⟩, ⟨45, 52, 1727661030947079351052756672329430075806209893612325667566217049291339329756061249570443006742103477409832543525854000⟩, ⟨47, 47, 1013647120526954666781186494570295749723931800704712162711560564528484409103075302817117352246805161696499951910656000⟩, ⟨51, 51, 816553640232935194031646539396339299361620223708921741788221008333031129719437568409779315127712485978645598436469600⟩, ⟨52, 52, 1277548747587513420244837419405109399765908329032027221530576937005207760524555915967321318686814313325995440332872800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨2512, 12⟩, 2257906436247541719035821391481989905635056050168571598429401685219975780011680643185179175856544978542977953352608000, leaf82_low0, leaf82_high0⟩, ⟨⟨7104, 0⟩, 948981712467021913507736642260607579520028956615802228759181823307339844510588381028357381182068116281721137089368000, leaf82_low1, leaf82_high1⟩, ⟨⟨13831, 3⟩, 747600710232559009028390884209732283549776132488919466109779228924283223490156754314243591563735508430666461887924000, leaf82_low2, leaf82_high2⟩, ⟨⟨4801, 8⟩, 1795985891606206309562058583103079552237131498114968591370748895290192649557305253748732843273563303546152069445780000, leaf82_low3, leaf82_high3⟩, ⟨⟨5056, 0⟩, 947754566646545912710903515508304693403849560138858717681556627506047719453904643912429333682549138184268102382336000, leaf82_low4, leaf82_high4⟩, ⟨⟨13831, 7⟩, 1379379603664332088840854844173712378458899739691776456511015544591299096275156801841011328107643549309758320454108000, leaf82_low5, leaf82_high5⟩, ⟨⟨9775, 4⟩, 763985654468557915059213302921415900670833697288636350404983203051075210843455748987145501848237534932742159194602500, leaf82_low6, leaf82_high6⟩, ⟨⟨9775, 8⟩, 54096561573307339056243647642696563655080380772272835365687464989368530160947022571601187849748073953500955959282000, leaf82_low7, leaf82_high7⟩, ⟨⟨9246, 0⟩, 163604327311656363094290726893291239664874941922093181457780951425953864520121971056224412147696568960569811675188000, leaf82_low8, leaf82_high8⟩, ⟨⟨9278, 0⟩, 435478247293448390936489630800987959152819043298001742179830096718116382912618409176938921580465995806565763320044000, leaf82_low9, leaf82_high9⟩, ⟨⟨2424, 10⟩, 2070969377402371868920842672382019962149036799261758040767227195047542720302921369155237393439850507916854778643220000, leaf82_low10, leaf82_high10⟩, ⟨⟨11326, 8⟩, 360059113639561309733350154590430218343236793063138480036125822360849372648410645336412093935439054871866545101496000, leaf82_low11, leaf82_high11⟩, ⟨⟨3352, 6⟩, 149381397714269446282814881286571931695996096995930088186488518987035868349718918430869582477628561226789525016888000, leaf82_low12, leaf82_high12⟩, ⟨⟨11576, 6⟩, 1593401575618874093683358733723433938090625034623254273989210869195049262397001796595942213094704653085754933513472000, leaf82_low13, leaf82_high13⟩] }

def tree82 : ProofTree 39 := .leaf leaf82_data

theorem checked82 : CheckTree leSystem78 graph tree82 := by decide +kernel

def tree78 : ProofTree 38 := .split normal78 beta78 tree79 tree82

theorem checked78 : CheckTree geSystem77 graph tree78 := ⟨checked79, checked82⟩

def normal83 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]

def beta83 : ℤ := 20

def geSystem83 : LinearSystem 39 := leSystem77.append normal83 beta83

def leSystem83 : LinearSystem 39 := leSystem77.append (fun i => -normal83 i) (-beta83)

def normal84 : IVec := tab [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0]

def beta84 : ℤ := 20

def geSystem84 : LinearSystem 40 := geSystem83.append normal84 beta84

def leSystem84 : LinearSystem 40 := geSystem83.append (fun i => -normal84 i) (-beta84)

def leaf85_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf85_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf85_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf85_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf85_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf85_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf85_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf85_high3 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf85_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf85_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf85_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf85_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf85_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf85_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf85_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf85_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 4, row := tab [24, 30, 35, 39], coeff := tab [1, 2, 1, 1] }

def leaf85_low8 : Dual 40 := { den := 3, massCoeff := 2, terms := 7, row := tab [0, 3, 8, 27, 28, 30, 33], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf85_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf85_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf85_high9 : Dual 40 := { den := 3, massCoeff := 5, terms := 7, row := tab [0, 3, 8, 27, 28, 30, 33], coeff := tab [1, 1, 4, 1, 1, 1, 1] }

def leaf85_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf85_high10 : Dual 40 := { den := 3, massCoeff := 3, terms := 5, row := tab [7, 30, 33, 34, 35], coeff := tab [2, 2, 1, 1, 1] }

def leaf85_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf85_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 34, 39], coeff := tab [1, 1, 1] }

def leaf85_low12 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [30, 35, 39], coeff := tab [1, 1, 1] }

def leaf85_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 38], coeff := tab [1, 1, 1] }

def leaf85_low13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf85_high13 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf85_data : Leaf 40 := {
  den := 3732447909348937457611019267396566720845028758242377291361151447590272773461364857099328558650840457943410415932490
  productCount := 82
  products := tab [⟨2, 22, 239394112999297257019607974541461434964334349557928418231316315316254166450896689581119892709845019544892752112000⟩, ⟨4, 49, 88643831500932967272544611936744555208100395231194289864402751529319795611391688977281723908526135930344662813290⟩, ⟨4, 52, 713776241055645575428946717799247655521816047970480336739905196749808520667526420464841591526143874562829268717000⟩, ⟨5, 22, 46589939908512837751830148619940199831982104216701867802299424119359261873276893250341514865419970705780098712000⟩, ⟨5, 25, 54968657624018582914530415897523947109898702569533704279917991801764077582445819069704192796543608049202178320000⟩, ⟨5, 47, 70218283769495228854784367746373933594656417884410131357284531640256369438531005054743691724325677026093723304000⟩, ⟨5, 53, 675722273646481898383838754744535592640639748413341372207767177175466184807425015464957931257191552408882581840000⟩, ⟨11, 33, 65710772054064467955926324638061197337361301135058776771239993720770789926902660472410469909952658213746970210000⟩, ⟨11, 44, 585942247838651419209576155869369782020720212960016584955418300997427964199804712651188757923930541973076209201600⟩, ⟨11, 48, 138652368020905507887725666525451217192970392033573820544616436549770976014436376755841208396341873998002643166000⟩, ⟨12, 15, 90800339565616355720916375863502745411626525204808491538440718595974182444447312652785376602843673168086722472000⟩, ⟨12, 22, 495954011087439895795461650215445193668561343353942767644466214958267304415927677950540623320365003322290590832000⟩, ⟨12, 25, 30274163347272343521757018164650210963308057162571691360654717848642486761224215299919354387250494676460944792000⟩, ⟨12, 27, 713776241055645575428946717799247655521816047970480336739905196749808520667526420464841591526143874562829268717000⟩, ⟨12, 36, 66915033215214653424441309073659131631193420598091726465055547390553840260224382536845084099537447965871416676000⟩, ⟨12, 44, 666629483272192265430576082120294705904031863866222924467546317730717672663076273789531685455802265002751301416000⟩, ⟨12, 47, 861630701218328047656658441490411201147492037027847295238465073024829062490090815349830415510722776980431825572000⟩, ⟨12, 49, 1440312727761447943267796393682057280304357299033170377823764005955479540028550519954752976867280265318960513187600⟩, ⟨12, 52, 27283419975664194297489877481300263221945335559001012577532395053653368917018063704918967038635314229099619210000⟩, ⟨14, 14, 229031909141166518311837753329387845992221116865286681946303759932213825981586182046565219667962265083187167077400⟩, ⟨14, 22, 721026380629598298389118853073998774419955367909235850571697022008821304016104647183631247102844167854478118577000⟩, ⟨14, 41, 523773596788530499257841015929992994992605464764688877631879700468680267317556757279047279905942809961550693940000⟩, ⟨14, 48, 103485356358711509608963453958647209115400792175730273214596071441953258812793099302206507140997531974329794120000⟩, ⟨14, 51, 831869860654452428260981305832212996035739201588286494730822042795651357133790997980511558323550574909494188552000⟩, ⟨14, 52, 766163488105601213992539137454238309138096124885744948610723926786491714844959552242077671638154434163770866421000⟩, ⟨14, 53, 883834661944683709568278420199659929676701567122172168529728156869299541858442179530569542185511048094886849992000⟩, ⟨15, 21, 285986934165689409108961427437754135736318431641310354176336970074087105458488565941742813976926426241440060477600⟩, ⟨15, 27, 477488936375803212779950776900879659969567834260725610312123451173532733626618905948773734441617610218442802720000⟩, ⟨15, 44, 201386970467852254310968448171324245077092908514640567658620412410419830998996642886668058860718218698246110140000⟩, ⟨15, 45, 47007202174695992190133693191963173913880628519790157690257325482868776673149510262379278222736914188171636120000⟩, ⟨16, 17, 236294045348946645058202979187687114223789012657178266052781283894892601705489394320357189063242709939275435897600⟩, ⟨16, 22, 1934612743634396689246412232444039064541699853817643799847667068464453083167916861188394114775552861356995798942680⟩, ⟨16, 28, 236294045348946645058202979187687114223789012657178266052781283894892601705489394320357189063242709939275435897600⟩, ⟨16, 41, 65710772054064467955926324638061197337361301135058776771239993720770789926902660472410469909952658213746970210000⟩, ⟨16, 42, 236294045348946645058202979187687114223789012657178266052781283894892601705489394320357189063242709939275435897600⟩, ⟨16, 44, 1338914347148594860724817530339466631714665953032575405804846906975857898624863606273394793873143306282900170145600⟩, ⟨16, 53, 609024748414856188635824941765216294842921089202658531057037498688676818256646334605969612734279786725973416114000⟩, ⟨17, 17, 1177031686246731323320269049718481414252064234821559275548804351768348245546460879120813659845426325181105166744000⟩, ⟨17, 42, 410850234945164630035131289923059219569163806538705480562878521980037893980175270004863477601328806270385707694400⟩, ⟨17, 45, 52384166353275253051180564764096505386135044273281944148862198503014468320674682313444416714179803319871268883200⟩, ⟨17, 49, 428629276366795080730176661773360319027452162174270324804625542079656813445449863010847093476228293507338894020000⟩, ⟨18, 44, 520233353856878627343774571461914646278026716020316228155839742831800898922097432537488919637174626973275851024000⟩, ⟨19, 48, 591078045633699694389757713525916507134742166225346074783138599966964019940179844494612288211722301827666233184000⟩, ⟨21, 21, 457461384004332428922036461191615959836823646939786050062873065105792156769465760924538226717901804765027017352000⟩, ⟨21, 27, 463277387118305165873053343033826451538041157311757734289487010784917745358519337576858279949728290621684344928000⟩, ⟨21, 45, 837249884306332630673384764455674665483828998641740636263544288352489214747501194590618407636610492848591856560000⟩, ⟨22, 22, 1201163869713136456789932804958504295637533706825720822239362669748852130122376477563631385326350082685100694126000⟩, ⟨22, 26, 217826415644090698714505042032522505561874679048832326679612172226339624161728056084524763104417700673538778016000⟩, ⟨22, 27, 284974309005622532505361927083579080202410156014778762973131578282570755551496415978759128042144635239596616512000⟩, ⟨22, 33, 217826415644090698714505042032522505561874679048832326679612172226339624161728056084524763104417700673538778016000⟩, ⟨22, 38, 416692232355598603816209037896222201935165124901106373911403851728524179823548609311489678408248435498976002480000⟩, ⟨22, 40, 1221956931720749847761252650774957178815215857365894794051548889913024025776539986370686992338843463299558357384000⟩, ⟨22, 41, 535638097940551156198903561080208160036090777130237894560312327441128857370562877548540428920945393488302020374400⟩, ⟨25, 43, 104768332706550506102361129528193010772270088546563888297724397006028936641349364626888833428359606639742537766400⟩, ⟨25, 52, 3732371852670861779896615239441876008762121904471338520606431643339780867848071114832914690885310986540827907928⟩, ⟨25, 53, 603067716652925503876425108663000322026449722478193374194677886392051107145935154686743213412766533448708834996000⟩, ⟨26, 42, 25105640264602209281815797574721139072390954514381200811254024506769826465345769830714672808645589595566107004000⟩, ⟨27, 41, 65710772054064467955926324638061197337361301135058776771239993720770789926902660472410469909952658213746970210000⟩, ⟨28, 33, 52384166353275253051180564764096505386135044273281944148862198503014468320674682313444416714179803319871268883200⟩, ⟨28, 41, 46589939908512837751830148619940199831982104216701867802299424119359261873276893250341514865419970705780098712000⟩, ⟨28, 44, 225678298068470712272818595873229712157709696549429771013412145876358843172208951129432051076786245697817501409600⟩, ⟨33, 47, 898923361699601921637072121048677179575102599527604066230563114100144406200028395262575228368152364364058552472800⟩, ⟨33, 53, 784864481018786934286831090351205926413977634768830043190381054142308205353194383004864346426168253169728382924288⟩, ⟨38, 53, 73803963188406871353887871966364779834279246698585789955494411026492842019594626564492663379088070355327105524000⟩, ⟨40, 40, 686305151750561485975951920602662339142657176388936302277756952049884139427982849830737462051958947147305887352000⟩, ⟨40, 44, 599612707413945198632983589107076704550841470101332614486248622562153387384207000985963012039782207383741852496000⟩, ⟨41, 41, 245257409673712542287113307251258280145659145455105876503409486718862542092764529648518886497840028984164318920000⟩, ⟨42, 42, 655967466876525207145345058767315249593342893110646814522598664791641131390428516288765874482624177834761745776000⟩, ⟨42, 51, 27283419975664194297489877481300263221945335559001012577532395053653368917018063704918967038635314229099619210000⟩, ⟨42, 53, 72658878279453251862741485194052914105000323959995319560985861909278520992944007358427642547972242565856280994500⟩, ⟨43, 47, 43086543753776182163308689632806649451799387064604196486077132967847398185836318785949953141533171561798879168000⟩, ⟨44, 44, 239657561066234282709151083795741512141567827550264894481044558151291192567086671584008206467372600188411055140640⟩, ⟨44, 47, 16274877264553176365828264125473296549834833885776185409621068212237416574918914744910965221883623487823377505500⟩, ⟨44, 48, 230823463467392852198973871284036672653900187791109616793629961606777579925259940590600325107259605935430430712000⟩, ⟨44, 49, 469237061062426682824372619491539198333415556617503920122377219289545691574901674183146137608418566935352066856000⟩, ⟨44, 51, 111334955832511501957143352312896869579551931809514359279453216633715054296604394050413648449703878859882650662625⟩, ⟨45, 48, 14840444742230066719270835942114815144183387294120630300621994605724774822457539223987732369325292193005279952000⟩, ⟨45, 52, 104768332706550506102361129528193010772270088546563888297724397006028936641349364626888833428359606639742537766400⟩, ⟨48, 48, 125553793209111558345146078391011119560805324003623008338442654668922292190607896829241778592472235021251091704000⟩, ⟨48, 51, 14840444742230066719270835942114815144183387294120630300621994605724774822457539223987732369325292193005279952000⟩, ⟨48, 52, 223569695001915181491311395374222190208712792946702473780085755674263080270433544316114690302614302022412320608000⟩, ⟨49, 49, 140387527532367044898835073857087424454087594331606766663536339373351031345776993943131680980121943722028546472000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 7⟩, 197622577036724330102829206420508476998235094821587117817909738034837976155613873709564676773710810358359119072000, leaf85_low0, leaf85_high0⟩, ⟨⟨12935, 10⟩, 632798070452826311921558116737861211637841987864683789788095517195678583685916625560504318150098410916059147841600, leaf85_low1, leaf85_high1⟩, ⟨⟨13831, 3⟩, 108913207822045349357252521016261252780937339524416163339806086113169812080864028042262381552208850336769389008000, leaf85_low2, leaf85_high2⟩, ⟨⟨2544, 3⟩, 588527637146214054242458198133018184670038090058149065917725744300208034418092076058559324573559818632448605428000, leaf85_low3, leaf85_high3⟩, ⟨⟨7136, 0⟩, 383088020068856780927805083227172024359748582570371988918548702395578681450681785979917930149518722958736002280000, leaf85_low4, leaf85_high4⟩, ⟨⟨9246, 0⟩, 417502511821673217966872055085816319039428730554071559582660143392455272279501216349234392646200555098232771372000, leaf85_low5, leaf85_high5⟩, ⟨⟨9278, 0⟩, 329437034137448181174425417322853649720227409822946629702473404828385873992608082352353553458282213455960738112000, leaf85_low6, leaf85_high6⟩, ⟨⟨12935, 6⟩, 140387527532367044898835073857087424454087594331606766663536339373351031345776993943131680980121943722028546472000, leaf85_low7, leaf85_high7⟩, ⟨⟨4833, 1⟩, 428913450472673618905246392156856469515205169132617907340407614262251061056573918168644340168035737679829947430400, leaf85_low8, leaf85_high8⟩, ⟨⟨11548, 1⟩, 84083471023874232838722245694560410710535912741532031753336382453211584006589837380466163248980723101044934096000, leaf85_low9, leaf85_high9⟩, ⟨⟨11548, 6⟩, 210274470573006297458964238841795831479556163632188085667967979906466527766088513511713503711848506283990304672000, leaf85_low10, leaf85_high10⟩, ⟨⟨12931, 6⟩, 88643831500932967272544611936744555208100395231194289864402751529319795611391688977281723908526135930344662813290, leaf85_low11, leaf85_high11⟩, ⟨⟨11576, 6⟩, 44327456682551802611598755812848883714514511929588343475135767735626851162091105876875471388186591289083466840000, leaf85_low12, leaf85_high12⟩, ⟨⟨11326, 8⟩, 77928643077743267931907351153182026556571776027423551529145276069731688449575111188819097941561438180522780495200, leaf85_low13, leaf85_high13⟩] }

def tree85 : ProofTree 40 := .leaf leaf85_data

theorem checked85 : CheckTree geSystem84 graph tree85 := by decide +kernel

def normal86 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta86 : ℤ := 20

def geSystem86 : LinearSystem 41 := leSystem84.append normal86 beta86

def leSystem86 : LinearSystem 41 := leSystem84.append (fun i => -normal86 i) (-beta86)

def normal87 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta87 : ℤ := 20

def geSystem87 : LinearSystem 42 := geSystem86.append normal87 beta87

def leSystem87 : LinearSystem 42 := geSystem86.append (fun i => -normal87 i) (-beta87)

def leaf88_low0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf88_high0 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_low1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_high1 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf88_low2 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf88_high2 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf88_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf88_high3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf88_low4 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf88_high4 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf88_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf88_high5 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf88_low6 : Dual 42 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf88_high6 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf88_low7 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 39, 41], coeff := tab [1, 1, 1] }

def leaf88_high7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf88_low8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf88_high8 : Dual 42 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 30, 34], coeff := tab [1, 1, 1] }

def leaf88_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf88_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf88_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf88_high10 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf88_data : Leaf 42 := {
  den := 8809671575805792311109333002427671480766142831292131504070392279871351102043650635811314270241848523935493385552301904405280
  productCount := 77
  products := tab [⟨1, 45, 93064616755430832099888056973426984619955404649672196013733035460444641994374692030411409737424140001054535224636497120000⟩, ⟨5, 20, 150426432243542265660250786065783235481592576250509305584848206614226736091108249698553542707107553200499695038295478628000⟩, ⟨5, 21, 258221709242043178849383664832893395160159066073186000175174426161012069717130594536865084775902572402925965825198413219200⟩, ⟨5, 22, 4355284699503447654839004162444109861434947946150108515578459204753610576155712396968632727344122494601763314932784782608000⟩, ⟨5, 27, 681824981610203709444709950932250593050899639394690080193449852059630100617239684964352245150773018821479487438031689072000⟩, ⟨5, 48, 1956928865394189572173253131562797806146739581509632616274076782230784274703757801284208482103251089578084925754724604696000⟩, ⟨5, 52, 2317420189819895564903268261734316092715718207734586292928423180218609965710122311268834235620909800137812972354673443424000⟩, ⟨5, 55, 821271930086928738864653413397463723693796837966060117748044305214110226962582515211459245188845835073434265708312719224000⟩, ⟨11, 48, 812825398341759256152835762268533320696756618662002248354970096136026503752526649575042989315991584633044496615340713654400⟩, ⟨12, 15, 1555273977659876435269305705067682725325254732998345346323620904371313105329520588578816559200129304370564321018778166576000⟩, ⟨12, 22, 293122590024588685139447860156880336258640027283501894539928551821644376835940687426162766146365833417955581566732026960000⟩, ⟨12, 36, 1536049330222795144351267315635449317101209557065114872327037209632483524299489431736062337207544269705909632254639993936000⟩, ⟨12, 39, 206559825157952339059204663954301611957260394226342741308605901361815021801576953170624074268767173236715573885306475248375⟩, ⟨12, 41, 3118665251654094605586989832395635193475797851868289572325340038932455611000009447452929655765603751248281900497988369512000⟩, ⟨12, 47, 241580628001990958980917535914066453781486268171316586789354313064782644787225025434069983307228206668727249863830517244800⟩, ⟨12, 51, 461032148284415926270017222386243338285791244858795802174601330533426553120794627028027130890224866786245952418786228616000⟩, ⟨13, 52, 225092042608272882904071094184648252977656382444423262303549587338611785381679142158427281979848445491745065451964620048000⟩, ⟨14, 14, 77600672260597608300648796185766978747884827348764400927677521014753148651661614272905312597406870951822706164039665334400⟩, ⟨14, 41, 150225327387601701133967028330401172332553013982794720951713382808592743128419602305908417650012489626702235552950163817000⟩, ⟨14, 52, 2759410486455116231265882113570563812983891783999194192731791721706717394546305964400754406418972759405069391711698003744000⟩, ⟨14, 54, 2203304801684824949964849748845883860877444205080989240625129614526026899216820833819990125533516514524966121443269069316000⟩, ⟨15, 17, 159659768238030793475713749916368395715756826455144147871386203951161369508465277813042762719820037284417834887193410820000⟩, ⟨15, 21, 24481164463164721666276108320509820676416046723122102673612551272511409991298009264666556950372405716944068016036322992400⟩, ⟨15, 27, 533364851128314973478522705772490617618747300365426790237783537810335041885339913662475995806384401210654623058312973552000⟩, ⟨15, 45, 953630140087129942672063387134246998049214852139690943623718406287126981349492013686654465748156969425787952681747849264000⟩, ⟨15, 53, 957134559011472343855698170466383956768266084787870594852206843299478351917844749315350549156495346094716465659226563444800⟩, ⟨16, 22, 4105598197092439772386909274445185604143412270162112090033836146216471176144221576121459763592129317099152996731914592768000⟩, ⟨16, 52, 206559825157952339059204663954301611957260394226342741308605901361815021801576953170624074268767173236715573885306475248375⟩, ⟨16, 55, 2203304801684824949964849748845883860877444205080989240625129614526026899216820833819990125533516514524966121443269069316000⟩, ⟨17, 17, 807392046533512012569900790967807330917562335636742194136360962497396170573934345285029494124864771327029527946098599352000⟩, ⟨20, 52, 966407827199065055526894764690447271517162654910374303396957923892226339584970282295299602141041808516314103326725884992000⟩, ⟨21, 21, 962871217681662631422765999495637094162718091852561630239744491520850105343359829272504045941068532546027558088920262176000⟩, ⟨21, 27, 981617635617452277950441534594776344797699113159569056355989949328786802556646570031182041399920190490541807132110190688000⟩, ⟨21, 52, 332092317935104050429484599826046263088774199026699827572483304218415648577607777851128946457225677551589096565362294505600⟩, ⟨22, 22, 939895093145303997202934359631319854099187945289571917175480330153297409866835471614091614601623737262582147632677377328000⟩, ⟨22, 25, 100046864059992051391592764653476666541390655339074846839531169287043533091372669440742585679540481567697120065535437616000⟩, ⟨22, 27, 388184206495858229357591799144136145146433889312800714498391514467880758752718841847567591447993121645507897415779868656000⟩, ⟨22, 33, 556128270799592179884175979387838065419333510587287123836931111260045292208737665006970769653379569441595726909744920169600⟩, ⟨22, 40, 186129233510861664199776113946853969239910809299344392027466070920889283988749384060822819474848280002109070449272994240000⟩, ⟨22, 52, 791391112441896308558803175095664407172306489988273686428617983993021906657470340310853596109997768482436810967378277958400⟩, ⟨22, 53, 1038778938759594889561591693004262862448422826216843562577604532903089605089816274009424624941360143324425714824370032680000⟩, ⟨22, 55, 633759583405972120439327568207355357735534512922172186067453012717598748538770936469570193411887896312799243920760541286400⟩, ⟨25, 25, 1273671214262988509282006167106922896321180371043495441424493531320693290577165531842784989511069347266923937312720325784000⟩, ⟨25, 34, 1418402367811569045546991881716337530691446902366785116930463187651474821195638728462778453327182421647175296986986959632000⟩, ⟨25, 52, 866468180437852508413143159658493653154051091885782285639095915824842039017850889704490498805315483240155216297914802540000⟩, ⟨26, 26, 1437476698512034275567618508808338176950413542122580156988273539285821824010974222289757337243464092715950900379185669520000⟩, ⟨26, 52, 461032148284415926270017222386243338285791244858795802174601330533426553120794627028027130890224866786245952418786228616000⟩, ⟨27, 47, 651838907894598668074707321847009207068098994816260241400747565796960338978026021758294951019034267721671841399629755056000⟩, ⟨28, 33, 1331107407595217022146851979814322040189052771888149407247337745194773863595058627983818638568360768823852857778150375616000⟩, ⟨28, 55, 1907709230771077296023680504074000907727031735628184596166966791382174361441396167275932825715603926894220948442424628224000⟩, ⟨33, 41, 649224250956854497227211712367111266556889636856276755985305227116324684852101903151378305866229543874759814789913537920000⟩, ⟨33, 47, 331185690441142789973839628219005507271766143561234290866407791745039533911505428048098724506081814291852945185627083488000⟩, ⟨35, 52, 53804757061900487178628809495625979508606696094773852029917695104420681299556064317948476814005287289986962672607303280000⟩, ⟨36, 36, 567255867309750850540400877253885326819310595970615754258275128386606611415319649523513941267655743143005406462631283152000⟩, ⟨36, 44, 207952363305084602019154358318038476756972262052587748553383019797962089364284213529077719713275715977637251911499552609600⟩, ⟨36, 45, 801201746067209072714490817762139585773616074574905178409138041645827963351571212298178227466733278009078589615734207024000⟩, ⟨37, 52, 46928749769644833865066022339635438996324690204067928447819587103855738002488196673482217796241033323215465845437040880000⟩, ⟨37, 55, 639351839774614382802300150334743084629615505938679913574256361357998877004881045528122134641422202875548204883091471006875⟩, ⟨38, 45, 801201746067209072714490817762139585773616074574905178409138041645827963351571212298178227466733278009078589615734207024000⟩, ⟨38, 52, 151005313511109498128432070014359641555463465768790539855927886353808697142585851539064743806035399749374625145644609112000⟩, ⟨38, 55, 1134537547136215832444586810972880495526445150377524310471148831360416836163885354728203870610542085837482555071534073006000⟩, ⟨39, 44, 326819006430381945606652620347967939808767990864918057941922810560102877510529666326821773873945589299129708990348934880000⟩, ⟨41, 46, 324999406756113007803925776402429723513375717886132903172470311904056028517882465726159064070019789561166369323519081808000⟩, ⟨41, 52, 3616877871694707340981534900544462583921827814915558159583987956825333658523476830067173610101679283652860610810371706576000⟩, ⟨41, 55, 576565742496963538308558812782100449575405960208109333995361020623633207271691433149156294532135162679430386919733962064000⟩, ⟨42, 42, 85750240930436430485118476711839804315230260954503365040545584997769695537087081100021237318061183267998681483197498913920⟩, ⟨43, 46, 778485011718520483957046148992438790539031540290338619370274803823808849886859269528546129414241385720925870608090707152000⟩, ⟨44, 50, 1176696842316691253932181337258292198179779466473770820606336251899458507483642734138196361320352143996984631615478849008000⟩, ⟨44, 51, 45103475981265607982903781962044705442731713512405102162233973685282024548962555451790995404984984944216297265982990160000⟩, ⟨45, 45, 990149121404921333789871749481348617641280594186193545382143268066352169283672520461614995685102563207575868340902294308000⟩, ⟨45, 55, 8813219206739299799859398995383535443509776820323956962500518458104107596867283335279960502134066058099864485773076277264⟩, ⟨48, 48, 567255867309750850540400877253885326819310595970615754258275128386606611415319649523513941267655743143005406462631283152000⟩, ⟨48, 49, 1134537547136215832444586810972880495526445150377524310471148831360416836163885354728203870610542085837482555071534073006000⟩, ⟨50, 53, 66550738346467204529682624560609221256276631868681444161276838410710629102557695088413941224313335929556689752331751824000⟩, ⟨51, 53, 841520285546720238954316807301137577831901270585771374483920472128650273765392215239634938268285017160503189609300186474240⟩, ⟨52, 53, 299277935591849759011618935440424505692954950573061770389361868015244871556383157755408494803147442253976662865830459064000⟩, ⟨53, 54, 533364851128314973478522705772490617618747300365426790237783537810335041885339913662475995806384401210654623058312973552000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨2544, 3⟩, 1083392968784250942247909545012616926066809581503911836550478097750366817846945050883862547914270551341005440930668216404000, leaf88_low0, leaf88_high0⟩, ⟨⟨13831, 7⟩, 672114461523620070665969203729571446282700487908701336560189914635221954218665001938643604351792363184844660032103561424000, leaf88_low1, leaf88_high1⟩, ⟨⟨12935, 10⟩, 583158581449131897109159805457608535216228562283975807550728008967400929568592920797606778156149515050364565760865239264000, leaf88_low2, leaf88_high2⟩, ⟨⟨7136, 4⟩, 1213796657215592188004587885591744402399550101002700659506059428361643561245194710846940667958583948121538222591501523216000, leaf88_low3, leaf88_high3⟩, ⟨⟨11576, 2⟩, 794404700501421509001112316657052505512546160898766004042994770878949253164071138386846916947397258683444836999694044080000, leaf88_low4, leaf88_high4⟩, ⟨⟨7136, 0⟩, 209526756772405344424591952341956266116131395431178768796446204055966896805165725653015405697095181173250864446313849088000, leaf88_low5, leaf88_high5⟩, ⟨⟨3384, 6⟩, 775289658548864665446881153539560685845620729342857792302762296443828352635155584474821881170913961126508130701900629824000, leaf88_low6, leaf88_high6⟩, ⟨⟨9246, 0⟩, 1679416138889613621221099639929746214361896763400686571269070127766887282371000028476619792143591002639603181943267486224000, leaf88_low7, leaf88_high7⟩, ⟨⟨12967, 6⟩, 183992050245079327763244237899447504039870079756241272703559884302799741061947460026721513614489896828807191769792824160000, leaf88_low8, leaf88_high8⟩, ⟨⟨4803, 11⟩, 1435295699383257395977102122105318629371592225024187276750084434605526094346957571745593567490405043747692216254472422297280, leaf88_low9, leaf88_high9⟩, ⟨⟨11326, 8⟩, 179283902492555349247675140163048365553196744738924178038019112102760218779955442580641594797159802038434074121722108424000, leaf88_low10, leaf88_high10⟩] }

def tree88 : ProofTree 42 := .leaf leaf88_data

theorem checked88 : CheckTree geSystem87 graph tree88 := by decide +kernel

def leaf89_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf89_high0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf89_low1 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf89_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 34, 38], coeff := tab [1, 1, 1] }

def leaf89_high2 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf89_low3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf89_high3 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf89_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf89_high4 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_high5 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf89_low6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf89_high6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_low7 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [40], coeff := tab [1] }

def leaf89_high7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_low8 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_high8 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf89_low9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf89_high9 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_low10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf89_high10 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_low11 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf89_high11 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_low12 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf89_high12 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf89_low13 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [41], coeff := tab [1] }

def leaf89_high13 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf89_low14 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_high14 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf89_low15 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf89_high15 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf89_data : Leaf 42 := {
  den := 2638871136
  productCount := 80
  products := tab [⟨1, 16, 843494784⟩, ⟨1, 25, 282909860⟩, ⟨1, 42, 153441416⟩, ⟨3, 47, 24041940⟩, ⟨4, 14, 177058758⟩, ⟨4, 38, 24667102⟩, ⟨5, 15, 419927282⟩, ⟨5, 44, 67792014⟩, ⟨10, 15, 6000790⟩, ⟨11, 19, 40482334⟩, ⟨11, 28, 129468444⟩, ⟨11, 38, 37676264⟩, ⟨11, 51, 212740414⟩, ⟨12, 22, 327401490⟩, ⟨12, 27, 271759544⟩, ⟨12, 36, 151519562⟩, ⟨12, 47, 343230478⟩, ⟨12, 52, 70399794⟩, ⟨12, 55, 928207960⟩, ⟨13, 47, 23642926⟩, ⟨13, 52, 172899022⟩, ⟨14, 14, 371636712⟩, ⟨14, 38, 55500644⟩, ⟨14, 42, 27944974⟩, ⟨14, 48, 117398378⟩, ⟨14, 54, 440064020⟩, ⟨15, 15, 248734298⟩, ⟨15, 27, 1121450830⟩, ⟨15, 33, 92344012⟩, ⟨15, 36, 172899022⟩, ⟨15, 41, 190196404⟩, ⟨15, 43, 126274322⟩, ⟨15, 46, 96695312⟩, ⟨15, 52, 60885376⟩, ⟨15, 55, 362388240⟩, ⟨16, 22, 62726286⟩, ⟨16, 25, 408508228⟩, ⟨16, 28, 23392544⟩, ⟨16, 47, 94183856⟩, ⟨16, 52, 136748684⟩, ⟨16, 54, 121132100⟩, ⟨17, 17, 478908022⟩, ⟨17, 36, 2251982⟩, ⟨17, 49, 68147812⟩, ⟨17, 50, 54580894⟩, ⟨18, 22, 69817256⟩, ⟨19, 22, 16315042⟩, ⟨19, 23, 70399794⟩, ⟨20, 45, 93153542⟩, ⟨20, 47, 149256096⟩, ⟨22, 22, 63978290⟩, ⟨22, 28, 71763880⟩, ⟨22, 39, 109659750⟩, ⟨22, 43, 32056294⟩, ⟨22, 52, 81677536⟩, ⟨22, 55, 563620564⟩, ⟨25, 26, 106599136⟩, ⟨25, 45, 36199342⟩, ⟨25, 46, 203107462⟩, ⟨26, 54, 223005650⟩, ⟨27, 27, 121132100⟩, ⟨27, 41, 125266094⟩, ⟨27, 43, 101873550⟩, ⟨27, 46, 282909860⟩, ⟨27, 55, 491856684⟩, ⟨28, 28, 515829656⟩, ⟨28, 33, 129468444⟩, ⟨28, 44, 325189880⟩, ⟨28, 45, 173230852⟩, ⟨32, 45, 213839992⟩, ⟨34, 47, 70202920⟩, ⟨37, 54, 408508228⟩, ⟨38, 43, 96019348⟩, ⟨39, 44, 303854064⟩, ⟨42, 45, 46933800⟩, ⟨42, 52, 124980688⟩, ⟨43, 47, 121173500⟩, ⟨46, 47, 161613774⟩, ⟨47, 55, 282909860⟩, ⟨49, 54, 24667102⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 7⟩, 95319888, leaf89_low0, leaf89_high0⟩, ⟨⟨11576, 2⟩, 83209571, leaf89_low1, leaf89_high1⟩, ⟨⟨3384, 6⟩, 442807022, leaf89_low2, leaf89_high2⟩, ⟨⟨12935, 10⟩, 102089301, leaf89_low3, leaf89_high3⟩, ⟨⟨2544, 3⟩, 266744458, leaf89_low4, leaf89_high4⟩, ⟨⟨11544, 2⟩, 57277969, leaf89_low5, leaf89_high5⟩, ⟨⟨9246, 0⟩, 528022358, leaf89_low6, leaf89_high6⟩, ⟨⟨9231, 4⟩, 163683199, leaf89_low7, leaf89_high7⟩, ⟨⟨7136, 4⟩, 54739622, leaf89_low8, leaf89_high8⟩, ⟨⟨4803, 2⟩, 198686699, leaf89_low9, leaf89_high9⟩, ⟨⟨4835, 2⟩, 27128456, leaf89_low10, leaf89_high10⟩, ⟨⟨6851, 2⟩, 151674250, leaf89_low11, leaf89_high11⟩, ⟨⟨6849, 8⟩, 155188242, leaf89_low12, leaf89_high12⟩, ⟨⟨4803, 8⟩, 257914828, leaf89_low13, leaf89_high13⟩, ⟨⟨5056, 0⟩, 32320710, leaf89_low14, leaf89_high14⟩, ⟨⟨5088, 0⟩, 22064563, leaf89_low15, leaf89_high15⟩] }

def tree89 : ProofTree 42 := .leaf leaf89_data

theorem checked89 : CheckTree leSystem87 graph tree89 := by decide +kernel

def tree87 : ProofTree 41 := .split normal87 beta87 tree88 tree89

theorem checked87 : CheckTree geSystem86 graph tree87 := ⟨checked88, checked89⟩

def leaf90_low0 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf90_high0 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [30, 37, 40], coeff := tab [1, 1, 1] }

def leaf90_low1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf90_high1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf90_low2 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf90_high2 : Dual 41 := { den := 2, massCoeff := 2, terms := 4, row := tab [25, 37, 38, 40], coeff := tab [1, 1, 1, 1] }

def leaf90_low3 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf90_high3 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf90_low4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf90_high4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf90_low5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf90_high5 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 34, 38], coeff := tab [1, 1, 1] }

def leaf90_low6 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf90_high6 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [40], coeff := tab [1] }

def leaf90_low7 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf90_high7 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [40], coeff := tab [1] }

def leaf90_low8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf90_high8 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf90_low9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [40], coeff := tab [1] }

def leaf90_high9 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf90_low10 : Dual 41 := { den := 1, massCoeff := 0, terms := 3, row := tab [30, 37, 40], coeff := tab [1, 1, 1] }

def leaf90_high10 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf90_low11 : Dual 41 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 38], coeff := tab [1, 1, 1] }

def leaf90_high11 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf90_low12 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf90_high12 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf90_data : Leaf 41 := {
  den := 2750164
  productCount := 68
  products := tab [⟨1, 37, 9348⟩, ⟨4, 15, 47064⟩, ⟨4, 36, 214008⟩, ⟨5, 34, 80718⟩, ⟨5, 48, 270210⟩, ⟨11, 52, 678378⟩, ⟨12, 15, 526626⟩, ⟨12, 22, 423906⟩, ⟨12, 29, 64902⟩, ⟨12, 33, 296046⟩, ⟨12, 41, 5534⟩, ⟨12, 44, 489324⟩, ⟨14, 26, 654804⟩, ⟨14, 48, 710970⟩, ⟨14, 51, 29430⟩, ⟨15, 15, 46446⟩, ⟨15, 21, 283374⟩, ⟨15, 25, 148494⟩, ⟨15, 27, 584856⟩, ⟨15, 36, 496962⟩, ⟨15, 43, 260604⟩, ⟨15, 45, 423630⟩, ⟨16, 28, 296046⟩, ⟨17, 17, 249180⟩, ⟨17, 22, 7656⟩, ⟨17, 27, 7656⟩, ⟨17, 36, 110376⟩, ⟨17, 37, 87006⟩, ⟨17, 43, 46866⟩, ⟨17, 49, 12672⟩, ⟨17, 51, 350568⟩, ⟨17, 54, 303702⟩, ⟨18, 47, 176946⟩, ⟨19, 48, 337056⟩, ⟨21, 27, 283374⟩, ⟨21, 52, 64494⟩, ⟨22, 22, 722098⟩, ⟨22, 25, 616224⟩, ⟨22, 27, 910914⟩, ⟨22, 38, 497382⟩, ⟨22, 42, 29358⟩, ⟨22, 49, 283374⟩, ⟨25, 25, 524040⟩, ⟨25, 26, 285150⟩, ⟨25, 34, 327402⟩, ⟨25, 36, 41184⟩, ⟨25, 37, 65634⟩, ⟨25, 46, 44448⟩, ⟨25, 48, 255192⟩, ⟨25, 54, 285150⟩, ⟨27, 27, 806100⟩, ⟨27, 38, 214008⟩, ⟨27, 46, 380130⟩, ⟨27, 50, 10896⟩, ⟨27, 54, 10896⟩, ⟨28, 28, 283374⟩, ⟨28, 44, 297486⟩, ⟨28, 52, 64494⟩, ⟨33, 47, 70836⟩, ⟨38, 52, 440760⟩, ⟨41, 44, 161436⟩, ⟨41, 47, 312732⟩, ⟨44, 52, 334236⟩, ⟨44, 53, 4764⟩, ⟨46, 48, 440760⟩, ⟨47, 54, 48264⟩, ⟨52, 52, 60078⟩, ⟨52, 54, 296046⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 3⟩, 111126, leaf90_low0, leaf90_high0⟩, ⟨⟨5767, 13⟩, 164910, leaf90_low1, leaf90_high1⟩, ⟨⟨9735, 3⟩, 214104, leaf90_low2, leaf90_high2⟩, ⟨⟨11576, 2⟩, 524013, leaf90_low3, leaf90_high3⟩, ⟨⟨4803, 2⟩, 108740, leaf90_low4, leaf90_high4⟩, ⟨⟨12935, 6⟩, 180006, leaf90_low5, leaf90_high5⟩, ⟨⟨9230, 0⟩, 55485, leaf90_low6, leaf90_high6⟩, ⟨⟨9246, 0⟩, 289710, leaf90_low7, leaf90_high7⟩, ⟨⟨4803, 8⟩, 141687, leaf90_low8, leaf90_high8⟩, ⟨⟨7152, 0⟩, 342117, leaf90_low9, leaf90_high9⟩, ⟨⟨6640, 3⟩, 225978, leaf90_low10, leaf90_high10⟩, ⟨⟨3352, 6⟩, 83646, leaf90_low11, leaf90_high11⟩, ⟨⟨4801, 8⟩, 308642, leaf90_low12, leaf90_high12⟩] }

def tree90 : ProofTree 41 := .leaf leaf90_data

theorem checked90 : CheckTree leSystem86 graph tree90 := by decide +kernel

def tree86 : ProofTree 40 := .split normal86 beta86 tree87 tree90

theorem checked86 : CheckTree leSystem84 graph tree86 := ⟨checked87, checked90⟩

def tree84 : ProofTree 39 := .split normal84 beta84 tree85 tree86

theorem checked84 : CheckTree geSystem83 graph tree84 := ⟨checked85, checked86⟩

def normal91 : IVec := tab [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta91 : ℤ := 20

def geSystem91 : LinearSystem 40 := leSystem83.append normal91 beta91

def leSystem91 : LinearSystem 40 := leSystem83.append (fun i => -normal91 i) (-beta91)

def leaf92_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf92_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf92_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf92_low2 : Dual 40 := { den := 5, massCoeff := 1, terms := 9, row := tab [5, 14, 27, 28, 32, 34, 35, 38, 39], coeff := tab [1, 5, 1, 1, 1, 1, 1, 1, 4] }

def leaf92_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_low3 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_high3 : Dual 40 := { den := 5, massCoeff := 6, terms := 9, row := tab [5, 8, 24, 27, 28, 33, 35, 38, 39], coeff := tab [1, 5, 1, 1, 1, 1, 1, 1, 4] }

def leaf92_low4 : Dual 40 := { den := 5, massCoeff := 1, terms := 9, row := tab [5, 8, 24, 27, 28, 33, 35, 38, 39], coeff := tab [1, 5, 1, 1, 1, 1, 1, 1, 4] }

def leaf92_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_high5 : Dual 40 := { den := 5, massCoeff := 5, terms := 9, row := tab [14, 24, 28, 31, 33, 35, 37, 38, 39], coeff := tab [6, 1, 1, 1, 1, 1, 1, 1, 5] }

def leaf92_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf92_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf92_low7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf92_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf92_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf92_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf92_high9 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf92_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_high10 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf92_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf92_high11 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf92_low12 : Dual 40 := { den := 5, massCoeff := 0, terms := 10, row := tab [8, 14, 28, 29, 33, 34, 35, 37, 38, 39], coeff := tab [5, 1, 1, 1, 1, 1, 1, 1, 1, 5] }

def leaf92_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf92_data : Leaf 40 := {
  den := 3864547
  productCount := 75
  products := tab [⟨0, 53, 547398⟩, ⟨1, 22, 1157754⟩, ⟨1, 23, 8390⟩, ⟨1, 25, 946530⟩, ⟨1, 32, 8390⟩, ⟨1, 45, 290488⟩, ⟨4, 20, 82840⟩, ⟨4, 32, 30122⟩, ⟨4, 36, 707808⟩, ⟨4, 38, 290892⟩, ⟨4, 51, 30122⟩, ⟨4, 53, 208052⟩, ⟨5, 20, 63324⟩, ⟨5, 42, 94584⟩, ⟨5, 45, 78708⟩, ⟨5, 48, 201724⟩, ⟨10, 33, 177606⟩, ⟨10, 52, 349932⟩, ⟨11, 44, 189444⟩, ⟨12, 28, 685496⟩, ⟨12, 36, 376464⟩, ⟨12, 52, 307370⟩, ⟨12, 53, 1640268⟩, ⟨13, 27, 364198⟩, ⟨13, 46, 373560⟩, ⟨14, 23, 579822⟩, ⟨14, 27, 112962⟩, ⟨14, 48, 157936⟩, ⟨15, 15, 662222⟩, ⟨15, 27, 173206⟩, ⟨15, 36, 373560⟩, ⟨15, 37, 34918⟩, ⟨15, 45, 579822⟩, ⟨17, 17, 765994⟩, ⟨17, 25, 274692⟩, ⟨17, 27, 82840⟩, ⟨17, 36, 623528⟩, ⟨17, 45, 312710⟩, ⟨18, 44, 189444⟩, ⟨18, 47, 369196⟩, ⟨19, 23, 312710⟩, ⟨19, 48, 675016⟩, ⟨20, 25, 364198⟩, ⟨22, 22, 1075784⟩, ⟨22, 27, 112962⟩, ⟨22, 28, 676736⟩, ⟨22, 38, 364198⟩, ⟨22, 44, 601240⟩, ⟨22, 46, 304584⟩, ⟨22, 52, 1504864⟩, ⟨22, 53, 1826100⟩, ⟨25, 34, 446266⟩, ⟨25, 42, 525234⟩, ⟨25, 45, 307370⟩, ⟨25, 51, 307370⟩, ⟨27, 41, 112962⟩, ⟨27, 46, 590446⟩, ⟨27, 52, 30122⟩, ⟨28, 28, 307120⟩, ⟨28, 40, 555788⟩, ⟨28, 46, 173178⟩, ⟨29, 44, 323276⟩, ⟨34, 47, 231878⟩, ⟨40, 44, 27332⟩, ⟨44, 48, 224126⟩, ⟨44, 51, 423446⟩, ⟨44, 53, 703168⟩, ⟨46, 47, 159486⟩, ⟨46, 52, 157676⟩, ⟨46, 53, 1111318⟩, ⟨47, 52, 284738⟩, ⟨49, 52, 472710⟩, ⟨50, 53, 256910⟩, ⟨51, 52, 312710⟩, ⟨52, 53, 74688⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 3⟩, 169917, leaf92_low0, leaf92_high0⟩, ⟨⟨13831, 7⟩, 393395, leaf92_low1, leaf92_high1⟩, ⟨⟨9246, 0⟩, 539601, leaf92_low2, leaf92_high2⟩, ⟨⟨11576, 2⟩, 862742, leaf92_low3, leaf92_high3⟩, ⟨⟨4803, 2⟩, 193041, leaf92_low4, leaf92_high4⟩, ⟨⟨7136, 0⟩, 318254, leaf92_low5, leaf92_high5⟩, ⟨⟨7104, 0⟩, 128012, leaf92_low6, leaf92_high6⟩, ⟨⟨2544, 3⟩, 299704, leaf92_low7, leaf92_high7⟩, ⟨⟨3352, 6⟩, 88803, leaf92_low8, leaf92_high8⟩, ⟨⟨12935, 6⟩, 173039, leaf92_low9, leaf92_high9⟩, ⟨⟨2512, 3⟩, 67061, leaf92_low10, leaf92_high10⟩, ⟨⟨4801, 8⟩, 477418, leaf92_low11, leaf92_high11⟩, ⟨⟨4803, 8⟩, 153560, leaf92_low12, leaf92_high12⟩] }

def tree92 : ProofTree 40 := .leaf leaf92_data

theorem checked92 : CheckTree geSystem91 graph tree92 := by decide +kernel

def normal93 : IVec := tab [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta93 : ℤ := 20

def geSystem93 : LinearSystem 41 := leSystem91.append normal93 beta93

def leSystem93 : LinearSystem 41 := leSystem91.append (fun i => -normal93 i) (-beta93)

def leaf94_low0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf94_high0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf94_low1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf94_high1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf94_low2 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf94_high2 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf94_low3 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf94_high3 : Dual 41 := { den := 7, massCoeff := 7, terms := 9, row := tab [13, 24, 28, 33, 35, 37, 38, 39, 40], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf94_low4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf94_high4 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf94_low5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf94_high5 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf94_low6 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf94_high6 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf94_low7 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf94_high7 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf94_low8 : Dual 41 := { den := 2, massCoeff := -1, terms := 6, row := tab [0, 22, 24, 27, 31, 40], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf94_high8 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf94_low9 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf94_high9 : Dual 41 := { den := 2, massCoeff := 1, terms := 6, row := tab [0, 22, 24, 27, 31, 40], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf94_low10 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf94_high10 : Dual 41 := { den := 1, massCoeff := 1, terms := 3, row := tab [33, 34, 40], coeff := tab [1, 1, 1] }

def leaf94_data : Leaf 41 := {
  den := 1439247324672420738890888463496353657681632375751104263740231483287660088523735537534547762340119709828000771982707556805085
  productCount := 89
  products := tab [⟨0, 36, 1439258291235462329358268076873652207846908853138454134257719421819309739786547445033838204748985840088174707133726609072⟩, ⟨3, 54, 161035892725646134753372651957891156122731060491015847189674900343419271584508805038751127804082331758117449749228152064000⟩, ⟨5, 27, 180087373778211002171955465074280806787651257900206973755970898626039757230548979608838614207831061072093932324039866000000⟩, ⟨5, 38, 252669788905781164487340395717818943155346220884306392458577409608278820984749440350384929278155291926590670807920893592640⟩, ⟨5, 45, 108989476410984180542690424908481961797535628920235634648146802689636525938192908182023017579539384156054723672989670604000⟩, ⟨5, 47, 334800725501297386775853803978630326424280936425255373477063074059572051768528416358138833725031465475056683210251911736000⟩, ⟨5, 49, 110712176248881717642943698221050169834377604087573394942901493986100749214349803464141400365306603083705746702594354544000⟩, ⟨5, 53, 120195017897608203094159432544052325708842495229977968385548302892833147433994326244795910032570551955971763550782307824000⟩, ⟨5, 54, 41760862336365746344074099639857266134418080712825612185716211203047329237329874052795305422768501059553255751030409382400⟩, ⟨11, 19, 69253014013421827563263945121535566486357538958544864200685244146117414257511697145979662571603921175790833188442912152000⟩, ⟨11, 22, 125723996757204662408088606454412904727174567353685041714820340628283901650193844611821590245348176383191271679217317872000⟩, ⟨11, 41, 410335161273990331842764532099026245752709276457479956819456984141410922597236463428725576059196391707882606749808443744000⟩, ⟨11, 49, 83034132186661288232207773665787627375783203065680046207176120489575561910762352598106050273979952312779310026945765908000⟩, ⟨11, 51, 420895791302809953663972832751923969484474058335781879490488561302365901078804887634717306666964475346755798805155427760000⟩, ⟨12, 41, 308786324301426463389592060129256291865336808491522886986201621408506453263295633661805287564327871146190209894144981582720⟩, ⟨12, 54, 848082218263492508475815164973216970343868198451766584182287002106510100219050776434746447220244191776094832499690831512000⟩, ⟨14, 14, 368371884279971105815366461351580293288110306692288374113527281235746320715469674493371952744361041743972235347930026784000⟩, ⟨14, 19, 117757496555628736038403751744207907914747087984055338257449770876125342346172063684586762206735205098123385129123086196800⟩, ⟨14, 22, 350362351106355978600348971428086964782347339030201619372719789199446679212487031277939598003693575783285961981765321648000⟩, ⟨14, 27, 290095490772403877075552919726203841447984969285144986971767500388970003230918805736219059086376878681469512239648681784000⟩, ⟨14, 28, 148001225179205515239523840989988080985747706209468457919199165582015457593549588237458772172399438101466549615837758608000⟩, ⟨14, 35, 383521243052495086300446251816990778664915682681110764912013081656097178098318645675195539186406182863905998094199477088000⟩, ⟨14, 36, 70453203067470183954600535231577380803694838964819433145482768900245931318222602204453618414286020144176384265287316528000⟩, ⟨14, 46, 107199927898917194186684794691278923067218038716519342413678412107921001308239395905968638698545152227257150600305154330880⟩, ⟨14, 47, 46490173606529065820455496426605185717800555148483040675888648887837730491086323931106483060532517041879129167172864896000⟩, ⟨14, 49, 120318947097991030708257331294199496740641057563955424980274956956323248087975923976373775846740615203138414670438520758400⟩, ⟨14, 51, 109965802026979144265575538457762191161336856194848181044410023240127036298298007036293256093180940591006606837183606086400⟩, ⟨15, 41, 23364582649926336515556299949247600776735533330169709971716224380183599671859536445354516310860159741691147843079977420000⟩, ⟨15, 43, 152093831167739659071128133368252875193215416965707481898076025006345843343392489299074878779736272729474430890843907808000⟩, ⟨16, 19, 38814948523070720856479721598534309812484057528005774926044213101923132140953275216662303256445141318451313568870728400000⟩, ⟨16, 22, 318635043838244943460179424148388293669672128837406356177131129033168009933982361189480127880638516192128734412344727712000⟩, ⟨16, 25, 83118259980163477987255603223706358507876195166050542707892610986525486492232223269431385684591887421505530199212174992000⟩, ⟨16, 27, 13097395976864672360186463793592386117919291889025366236925657023633759007157661279377698526532732619609274382410050032000⟩, ⟨16, 28, 246139472783088205151348718107635038156586239897046333665484653078759237483077957309964497156810894323173481246107292152000⟩, ⟨16, 52, 57570331649418493174330723074946088313876354125538165370308776872772389591461897801353528189959433603526988285349064362880⟩, ⟨17, 45, 95730482673918365943554528048935582632019166837190756636407943194403629481215311710966302609450893033387767217610256108000⟩, ⟨17, 52, 191760621526247543150223125908495389332457841340555382456006540828048589049159322837597769593203091431952999047099738544000⟩, ⟨18, 49, 190778876810938476406164189527111793632728658895545577250535907765522538607183676924563348777643347224163508937803916992000⟩, ⟨19, 25, 216805999838482158536007937420133009293277115768249174337779287180197295680476440155734607899615479966932458780283266720000⟩, ⟨19, 45, 173732953498245156916619341823801804970869471029730558218091575178188867997902768512960351342481130992892094825609602515200⟩, ⟨19, 52, 107981351757645169622973863938105458553776306556122458171442464329711830425917742535940584734507673511240240103558111472000⟩, ⟨20, 54, 141384092626883164804509777971032060152731664381150571687568464174303053908391526057407947265628851840891334365233629368000⟩, ⟨21, 27, 197516778615562943282264842033114732862946119098718226295711242550379540475247681659537836373221063826429626811490230912000⟩, ⟨21, 45, 403635565474973234266955628262890172256507399036594399663338072487873457750193752741333395968709995376683632950352378633600⟩, ⟨21, 46, 194653785290042036347634616954223454339950787514626993567642380819824677921951088877527298183264478372581005473004008604000⟩, ⟨21, 47, 125935100483102953818848456726444568186604524649614736747550449409189602231322901440460842915536261007715286874201078293800⟩, ⟨22, 25, 19241421005821688895164011722909788874958674507198584682589831842504140906237265307939013432473072728451533517830569640000⟩, ⟨22, 33, 56574618366173833701189782895976894962535725359215964396922933247614376563936613405418168425667682393403093833872901300000⟩, ⟨22, 42, 13097395976864672360186463793592386117919291889025366236925657023633759007157661279377698526532732619609274382410050032000⟩, ⟨22, 54, 37222197187124025759265553712249626065006263443235882782527226426361458787583123578461332881439288967797621736217067476000⟩, ⟨24, 54, 119534358643573751259833712332940811875051913728670713731842017075902267950846813616727303200252471567368045261386946208000⟩, ⟨25, 25, 86308844044914272587124665874108803387902151646876503999247355927576110813779992651948158145401095758934301724388791792000⟩, ⟨25, 27, 44308376269456908228651564999295025506964285287701878867806648867048813645233413912931324774650307178935314763140203464000⟩, ⟨25, 28, 348275329949106044713516764957764236884237419272570533945745516067063289802575620809937524764331850516963558869094194032000⟩, ⟨25, 42, 83786058351352916974284687528220374324852391191759943132726227660891252639579088003263543614106549552351697051769336880000⟩, ⟨27, 27, 13097395976864672360186463793592386117919291889025366236925657023633759007157661279377698526532732619609274382410050032000⟩, ⟨27, 40, 51454586509950134348865559438792469126293983513632170274790786275460511636904147677409946032905520330016460418468264880000⟩, ⟨27, 41, 251275466135116873617300934908726470171619417541734244514002667652338167380089378316858116324977899767460253621487393526000⟩, ⟨27, 43, 161491579922089277113034016499602708360775205962385601678523635912796565291010244816788932422622426939027476981540190388000⟩, ⟨27, 49, 95389438405469238203082094763555896816364329447772788625267953882761269303591838462281674388821673612081754468901958496000⟩, ⟨27, 52, 57570331649418493174330723074946088313876354125538165370308776872772389591461897801353528189959433603526988285349064362880⟩, ⟨27, 54, 256419580622409955230496036684386312892265370386736081390743115381601160536683740207178070961026212889272505293939798168000⟩, ⟨28, 33, 218458847776811246420451404525465067262477236637086788235546697954716656931886665764064727506542493584812232332797788877000⟩, ⟨30, 54, 89863055444711645941805257569150490318739525573599351786483992097479560792312126477440049037701029290500334181561983648000⟩, ⟨33, 33, 238473596013673095507705236908889742040910823619431971563169884706903173258979596155704185972054184030204386172254896240000⟩, ⟨33, 46, 290963568065979951989185005811214013910672384364206403358047061492119914962253375374408372203308488752960724577304730698880⟩, ⟨33, 47, 194454549071730836719847887561230390415344901345215911690909891177225062079656359001501169935379867852240595027279337152000⟩, ⟨36, 41, 191997344768622356875275480666194326623509405684467803266074907825444528978546449538114825708741340753989203659764933808000⟩, ⟨36, 43, 102140910990903778212522250616839834105264499254987067592483313806531658952593689647562711304766737038515624377232210966400⟩, ⟨36, 45, 77510214205922469690888777107239981626391078680106822436265776676647092638979851844483366887220990332098109887877568176000⟩, ⟨36, 52, 185996456098121285640145413011364285321754374867123303504074509896649258680107669819757552613715093180625654460358515633920⟩, ⟨36, 54, 130086807092436018230458845409733949555393684802898739057909255433668380326861019070366145429235258623354252375548366589200⟩, ⟨38, 38, 95389438405469238203082094763555896816364329447772788625267953882761269303591838462281674388821673612081754468901958496000⟩, ⟨39, 45, 66099269671554566237194533900864027323339517699691967647391558631701632493900697475628124958842312655901356920215592416640⟩, ⟨41, 44, 352471418261745876577535039234363806003324617095131624716176184935341160764052435518490988918118981246083601747035087936000⟩, ⟨41, 45, 114288343449383953475286428715404414889593031406687474994892928515934420790587212997303437523809104394619525869299959536000⟩, ⟨41, 47, 126993378638423146708082477371204606574727251747510658905092890160527329981165951032397488654322280007780121217681759624000⟩, ⟨41, 49, 83034132186661288232207773665787627375783203065680046207176120489575561910762352598106050273979952312779310026945765908000⟩, ⟨41, 52, 393679473779111754795055679850734280381654480417283042605787959497634722941614448200432214828399068024118375774813454834400⟩, ⟨42, 42, 178666546498195323644474657818798205112030064527532237356130686846535002180398993176614397830908587045428584333841923884800⟩, ⟨43, 43, 284939864016269276187980818687413804154662590867006093053912660100065656576238439262479528974871474121502796065492117692000⟩, ⟨45, 46, 138110644108453455847510573033330262369147819240558730055033681891751944726991926543651140859751166473107673916872755416000⟩, ⟨45, 52, 425327030042972761196911154370224952178848414582932524269438092442401057555968502664061430254952398121295326617950020328000⟩, ⟨46, 52, 270604348145510479280170237594013121723282449660329186399695180548671872563173176648924125273053122826495657746217193028000⟩, ⟨47, 52, 114921764699409539606553724769379073630361543406492535435027026076827013443032305496998487831668070881565280797750033424000⟩, ⟨47, 54, 161266290463732526060625218252108018469593401616718354802370971360476874458010737817044521736934557985783431040285029691200⟩, ⟨48, 54, 83382722162256003967859359617365241260652150181824798710144953908927264521638768855864681887220842120977375980039576848000⟩, ⟨49, 52, 375954012750160344608096410581771948751567220212947122141198476939608612767462261367678053483244322344932179435986634032000⟩, ⟨49, 54, 375954012750160344608096410581771948751567220212947122141198476939608612767462261367678053483244322344932179435986634032000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨9278, 0⟩, 156819910667302190850174487794949998433682562690630595742366522958520431695870786989159126425434292503554144845079170480000, leaf94_low0, leaf94_high0⟩, ⟨⟨9246, 0⟩, 64407427834977660177822667811901819972495060553528067970224965520313344637607975165025461830419331914444995499960226912000, leaf94_low1, leaf94_high1⟩, ⟨⟨7104, 0⟩, 227327516824917088238680169083665388965759245415228671105092504251138459905923489809167603768199976754369646901403498616000, leaf94_low2, leaf94_high2⟩, ⟨⟨7136, 4⟩, 261683325679174968974230559431573128699437973297900751683221713058056316324826808187970582681633789106940855842495747104000, leaf94_low3, leaf94_high3⟩, ⟨⟨11326, 8⟩, 48297258095149742595915036136699738518352646078471615243547631604674823482770048491068396132516303358663580776299550640000, leaf94_low4, leaf94_high4⟩, ⟨⟨13831, 3⟩, 92998228049060642820072706505682142660877187433561651752037254948324629340053834909878776306857546590312827230179257816960, leaf94_low5, leaf94_high5⟩, ⟨⟨12935, 10⟩, 249627454306421650620404219295159190520873080219135676402422880749148572754306331929988198113645240557298594191215455232000, leaf94_low6, leaf94_high6⟩, ⟨⟨2544, 3⟩, 92213784991216807534260894372558118844462753153343166893396596121588940614464723237092648796731504829769987517361880732000, leaf94_low7, leaf94_high7⟩, ⟨⟨3384, 6⟩, 164445082820634219633452267630659959036097775939985153863622138185623863089868413841075548166466531779538667245815072624000, leaf94_low8, leaf94_high8⟩, ⟨⟨12935, 6⟩, 33732616200831148344334408051726223621411926245432518771665298948890072026247205742980582923804355627066594698446717400125, leaf94_low9, leaf94_high9⟩, ⟨⟨11576, 6⟩, 47694719202734619101541047381777948408182164723886394312633976941380634651795919231140837194410836806040877234450979248000, leaf94_low10, leaf94_high10⟩] }

def tree94 : ProofTree 41 := .leaf leaf94_data

theorem checked94 : CheckTree geSystem93 graph tree94 := by decide +kernel

def normal95 : IVec := tab [0, 0, 988347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta95 : ℤ := 2799080

def geSystem95 : LinearSystem 42 := leSystem93.append normal95 beta95

def leSystem95 : LinearSystem 42 := leSystem93.append (fun i => -normal95 i) (-beta95)

def normal96 : IVec := tab [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]

def beta96 : ℤ := 20

def geSystem96 : LinearSystem 43 := geSystem95.append normal96 beta96

def leSystem96 : LinearSystem 43 := geSystem95.append (fun i => -normal96 i) (-beta96)

def normal97 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 36473, 0, 0, 0, 0]

def beta97 : ℤ := 94020

def geSystem97 : LinearSystem 44 := geSystem96.append normal97 beta97

def leSystem97 : LinearSystem 44 := geSystem96.append (fun i => -normal97 i) (-beta97)

def normal98 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 878739]

def beta98 : ℤ := 1738960

def geSystem98 : LinearSystem 45 := geSystem97.append normal98 beta98

def leSystem98 : LinearSystem 45 := geSystem97.append (fun i => -normal98 i) (-beta98)

def leaf99_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf99_high0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf99_low1 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf99_high1 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf99_low2 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf99_high2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf99_low3 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf99_high3 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_high4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf99_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf99_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf99_low6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf99_high6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf99_low7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf99_high7 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf99_low8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf99_high8 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf99_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf99_low10 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf99_high10 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf99_low11 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf99_high11 : Dual 45 := { den := 878739, massCoeff := 0, terms := 2, row := tab [22, 44], coeff := tab [878739, 1] }

def leaf99_low12 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf99_high12 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf99_low13 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf99_high13 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf99_data : Leaf 45 := {
  den := 11925114756188992434841282416492165445215434532846860456242500724630225282614181061984
  productCount := 76
  products := tab [⟨1, 16, 908207098836150813465811355036739017681114046775174215661035139975846300623195897330⟩, ⟨4, 15, 1733629010877634571243838953951160767732011563544845429173342888009361088559249761568⟩, ⟨4, 32, 571445187888288080042636084606149143601918220364487897282608547216236713777702459316⟩, ⟨4, 37, 494438596999105694829895364722671803170128472433752577064876582884156269287015503056⟩, ⟨4, 57, 15667622292882079347534781471393884341894503341224683938327215946487448627140692⟩, ⟨4, 58, 148804835584743745247999141355882519258745250941672735479664405056469916835464⟩, ⟨5, 34, 788387244365716571130365098484916495389471830919028600499153737784191447584626892870⟩, ⟨5, 47, 1455923526066894360174561912674830653621686063749543372911063023757091380966239987254⟩, ⟨11, 22, 1149074850361973739835081507910536647532034805623892682654355184314990924646659451898⟩, ⟨11, 28, 10811438005322011928833143415234468902148428879447824645588318665226395864939247244⟩, ⟨11, 41, 315053890387725931839306869241700256052600128693777520461060707516691916874480678350⟩, ⟨12, 22, 894150077535094050512170408134734060188854812322746295436351418207982109973049559836⟩, ⟨12, 55, 283272499513236029133355974313685575787650307496038089354866652277420432195708⟩, ⟨14, 14, 315053890387725931839306869241700256052600128693777520461060707516691916874480678350⟩, ⟨14, 16, 164367969349183399188296241211323376294103864525387414184592608976409201662487760456⟩, ⟨14, 23, 1412024347954461487038471568773575152946335700092853767153486497461303531055957450118⟩, ⟨14, 27, 834020959974247807995774638668836391479434676930115162193294476798299007772178773548⟩, ⟨14, 36, 518967069586521876156467769427136135426834548236337641732233769281607090897698095198⟩, ⟨14, 45, 325865328393047943768140012656934724954748557573225345106649026181918312739419925594⟩, ⟨14, 55, 10938909113218345306692025589428074251399992997851791572785993851578844135652⟩, ⟨14, 57, 35392134343632421697438290281007854134705554887481004149228102002212562498021674⟩, ⟨14, 58, 1961930609725781898840614481687275768488081759894581974643815994842962688888380⟩, ⟨15, 15, 1652734642752102885515810758136966436171477303096685910254323350966775788792411055054⟩, ⟨15, 22, 1071140491083065036338258721519357581308919587281473876165821900262360139770184357484⟩, ⟨15, 43, 2377016335476718859840998317535839891846702845930723086381634035606084010306882040326⟩, ⟨15, 55, 2191119320391578578041233309580923780445322870700088158523527572224594033306908⟩, ⟨16, 19, 669652990625064408807478397457513015185330812404727748008701867821889806109691013092⟩, ⟨16, 25, 185886703217302394098569469102906618238258246452607563765301340265305749112745424724⟩, ⟨16, 28, 98207802736776328764842312851363871583412592040239850726093320605653092331988553776⟩, ⟨16, 53, 398138558897152978501223944706481125812081822051635519521627372191424877570186163176⟩, ⟨17, 17, 3193857608019748683462276914485643641685456966845167705360397473731042595150259041456⟩, ⟨17, 45, 194181176914482514106593654925856372182037597038342185417156593500318696584637884136⟩, ⟨17, 47, 190290385085384260766821827761804018663405276122043639239785854993387908828310946422⟩, ⟨17, 52, 928341654708246214135835322648881044976712564165672069800714993644834240280896185502⟩, ⟨17, 55, 1601125553419801363054178680647393340216249898383133354660386057570381652603506⟩, ⟨17, 57, 5323970523797946812891554161320877695337306967848605418176640076229503923029032⟩, ⟨19, 27, 978204884406867709538804293077278200117201038385872761308277110440740326283961091424⟩, ⟨19, 42, 677863870160697787009229901050550480151660732965523882769928097316787987359699148752⟩, ⟨19, 58, 2302335747949261798847738524877160977416181159154798001520897907595808756335318⟩, ⟨20, 25, 440684575471385946087154567130222294511007677297253339379943727581319395527623659420⟩, ⟨22, 22, 2020254544386304469653625669009787706034736152312100460030826845973734451097597164450⟩, ⟨22, 39, 1296400563286286144026189981013697416000153505821634945275657434255600000949749310672⟩, ⟨22, 44, 1718737024470653767427230038692801805024409201878469605577059031936375658589650736312⟩, ⟨22, 46, 80886162349419313923285045292976399258185049879752194767628723512831496693896262744⟩, ⟨22, 52, 896432578003974519772338812711801666936709883059425428387720727726487751830970433806⟩, ⟨22, 55, 2202058229504796923347925335170351854696722863697939950096313566076172877442560⟩, ⟨22, 58, 2978224729331193301864724939225223916367601334940774445242313077798989950860660⟩, ⟨25, 25, 652578274292546719708510574807087385665931751124107913549694898357198239651727043430⟩, ⟨25, 28, 237885500108747670687945768261374059011814434666302977305836460985857721291507813084⟩, ⟨25, 34, 882011444861055665139780728583595454071623937742576152408382784298086602838118336638⟩, ⟨25, 37, 971339772483075540951317001643352858435328022795600427773542769879984135528333790698⟩, ⟨25, 43, 652578274292546719708510574807087385665931751124107913549694898357198239651727043430⟩, ⟨25, 44, 2168428769495286506941168818448705958192019241059281498308095187869787211739240302524⟩, ⟨25, 53, 1582683791096189260034944745203787184429924562600514647012459270967650064249520574636⟩, ⟨25, 57, 17892092076126085589573398810273007037148897845642198709996295845068906853061910⟩, ⟨27, 41, 978204884406867709538804293077278200117201038385872761308277110440740326283961091424⟩, ⟨27, 46, 3603382526687032407748835912406180521559449231389091064914452979394119503901860745452⟩, ⟨27, 52, 1065883784887393774872531449328820946772046692798240474347485130100392983064717962372⟩, ⟨27, 55, 2202058229504796923347925335170351854696722863697939950096313566076172877442560⟩, ⟨27, 58, 2978224729331193301864724939225223916367601334940774445242313077798989950860660⟩, ⟨28, 28, 1998483468080657227761521237352386493987840474717042740088068478022097510221375118020⟩, ⟨28, 44, 1998483468080657227761521237352386493987840474717042740088068478022097510221375118020⟩, ⟨28, 47, 167102738870398285109797580471990781643953048570777291124184427403363328815407483056⟩, ⟨28, 52, 1785284837343378277915091130903119034873246558536448420859840100779624263856313334628⟩, ⟨40, 44, 1689723419394649267441095307624470628460318128844726881210846065802398831938462239544⟩, ⟨41, 44, 3403713209254104669105041605930920118462639200427473766422590757200161807175612386390⟩, ⟨41, 47, 1705513817150220740772660180073669105699087706211108599533959867853223099109911892080⟩, ⟨41, 52, 287128117361559585793296847711714258748706412872345436458219440827992491891225441456⟩, ⟨42, 44, 941482410610233874566177369101405203827990976027906705859207473071345582632903590658⟩, ⟨42, 53, 2162093141395199581666149664402402644283130928822269081951943711055120822234884862102⟩, ⟨44, 52, 2084747259399999366876861344883723496368275457302032780089612791267143010985796954384⟩, ⟨46, 46, 873210182673894280847218739292869111532470113958893420706508954566518995479708302962⟩, ⟨46, 52, 1231090823780175743483460017879655012769257153003760800319652645426355023139127214126⟩, ⟨46, 58, 2464424825745819307975768479405576941084660545722700405026125966214610753633084⟩, ⟨47, 52, 955635126611158855590716471894380860414040416804918646822195535186341078339443879778⟩, ⟨52, 55, 3365096067951748645923058062829423350849437229374378925294983888811015157123976⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨11576, 2⟩, 1280976617035683414654668312464338383214762039824474541195739236136014130300690410770, leaf99_low0, leaf99_high0⟩, ⟨⟨7136, 0⟩, 531368597755056055924973892515763418905880237131327875858302320372949090966301903907, leaf99_low1, leaf99_high1⟩, ⟨⟨11544, 2⟩, 34493146543801882872639213142783934929577130916804794585560994567743927237495662469, leaf99_low2, leaf99_high2⟩, ⟨⟨7104, 0⟩, 657139569983303373995525266252156527017471185834033667332514697430092914187139116256, leaf99_low3, leaf99_high3⟩, ⟨⟨9246, 0⟩, 1790475552713228822766014786917097879805275206517158720883298528431805752713546231301, leaf99_low4, leaf99_high4⟩, ⟨⟨2392, 10⟩, 288525157384038267271654969738350181267705202206952284118558485860323604201148139653, leaf99_low5, leaf99_high5⟩, ⟨⟨13863, 7⟩, 394299057068534612869460854277120190129170899294507753128723398841704008704297686057, leaf99_low6, leaf99_high6⟩, ⟨⟨13831, 3⟩, 214060912409399114010639379791352353339082916644524161828959350896718217218529480808, leaf99_low7, leaf99_high7⟩, ⟨⟨2544, 3⟩, 1847038718954598334788416738775909989992001848860895725751596882791220200497048132671, leaf99_low8, leaf99_high8⟩, ⟨⟨11324, 8⟩, 999241734040328613880760618676193246993920237358521370044034239011048755110687559010, leaf99_low9, leaf99_high9⟩, ⟨⟨9863, 12⟩, 580148198260425703040398924699447402455097607026329628233134268064619779230613853298, leaf99_low10, leaf99_high10⟩, ⟨⟨12935, 6⟩, 1405652715208698383283745831657124826045496324094908830237515187984281017148088513302, leaf99_low11, leaf99_high11⟩, ⟨⟨4835, 2⟩, 402465064435309765886168646540994158044025101787434492375011156034466496407815244545, leaf99_low12, leaf99_high12⟩, ⟨⟨4801, 8⟩, 1499229714396586089596214981043532953075968595348986610669551978207237388690779127937, leaf99_low13, leaf99_high13⟩] }

def tree99 : ProofTree 45 := .leaf leaf99_data

theorem checked99 : CheckTree geSystem98 graph tree99 := by decide +kernel

def normal100 : IVec := tab [0, 0, 282439, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta100 : ℤ := 1327080

def geSystem100 : LinearSystem 46 := leSystem98.append normal100 beta100

def leSystem100 : LinearSystem 46 := leSystem98.append (fun i => -normal100 i) (-beta100)

def leaf101_low0 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf101_high0 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf101_low1 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_high1 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf101_low2 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf101_high2 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf101_low3 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf101_high3 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf101_low4 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf101_high4 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf101_low5 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf101_high5 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low6 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf101_high6 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low7 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_high7 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf101_low8 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf101_high8 : Dual 46 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf101_low9 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf101_high9 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf101_low10 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf101_high10 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_low11 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf101_high11 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf101_data : Leaf 46 := {
  den := 839768119884632292642262363807955623639650520822921828146620006013438142771673965896
  productCount := 80
  products := tab [⟨1, 25, 7851851295489146567514084106707719674786501089627421590013988983525939474106774604⟩, ⟨4, 20, 5881740379381697010162928302170457531258883559038326512863913360130831950406846350⟩, ⟨4, 26, 61963935197728080855558024714302542892463928287547614428719646210746899083570391124⟩, ⟨4, 32, 18926028789211492930241181193405127876845869796931046378936280517394504054903400814⟩, ⟨4, 45, 48047886437843372039844095802883158480201682814363878588967761148980636202427506670⟩, ⟨4, 57, 680168046735754940377926397487883788229779654976814983461744136142498176879068⟩, ⟨4, 59, 167916827245762278129430977884383273191285443848241319828029223106674350408138⟩, ⟨5, 21, 96501940299587227842233618603914202707819466429376736069895329373112052035981200328⟩, ⟨5, 24, 13975048840991579885964997831720073634867634591948141617260201610385761115107783902⟩, ⟨5, 30, 35897252464261868772240843152425254690834376374235629914790912223198487957758219070⟩, ⟨10, 52, 39526020598667983768220536219586024750812840645282224530146280237977299170789372388⟩, ⟨11, 22, 19797789139266405825876857213589841943521129032222062352615798421897094831549730804⟩, ⟨11, 28, 47810126454151698063054831166129519537385892712686218535417590247568794436357608290⟩, ⟨12, 28, 134619745865049378848192194719901780948648728841477675505172862010454063054404361122⟩, ⟨12, 41, 48791060336838430020201155567722478355501706425021941085754446839922721870109296142⟩, ⟨12, 47, 48640026256254101404690531355605643009371744782643077764171739626233140760045885574⟩, ⟨12, 59, 507398112584820975134626710153363828808690083018053467422125591901927736145280⟩, ⟨13, 27, 65203929130215759581409921405069810645341060124492180577194222269248046994913634214⟩, ⟨14, 23, 75566472050123355463028798524469575213031916385489958886079410872954920961794870246⟩, ⟨14, 26, 21129267222844922228546358651190193542947064584101682808739375984982040217247277582⟩, ⟨14, 43, 2124414484003883060398988107115339112445612750065425944914912190915632011100704364⟩, ⟨14, 45, 12971508385823824409953201563432238458125847922478382944183385779749619991273522836⟩, ⟨14, 57, 1172311462830620329065527557016967685222660667163766818361894245760039855653120⟩, ⟨14, 59, 53448436192691899738889422744548655003634273852208118882655362647032640684800⟩, ⟨15, 15, 210689783826216013964516093318125333151780570059903802935080197164190013934942503462⟩, ⟨15, 17, 30472007474262631642519867147461661941094448235533471137567393749952848995489647100⟩, ⟨15, 27, 243535183352307135743979028473021594292550646210703118789424433356498026258782030870⟩, ⟨15, 45, 144155321526228191309106811305781895512054751842733962324449656134774737663453897192⟩, ⟨15, 47, 8832884362725584898306482957687157193617704140627380626786482243971564048685325834⟩, ⟨15, 48, 181707465161803911123386663468321908999050925318554554940979833992336909410367004590⟩, ⟨15, 59, 643351184368319924385041242421627002641458599267645597601534610986219712611810⟩, ⟨16, 44, 163351962637277807013896834357304689158827909965611473703177212878174759572365876664⟩, ⟨16, 53, 86251510621119124274685049962170951667928149562972970461565156405637349684920137238⟩, ⟨17, 17, 215065651034823311175144990506893823060934697537998394688488264076855564408537800294⟩, ⟨17, 45, 19797789139266405825876857213589841943521129032222062352615798421897094831549730804⟩, ⟨17, 47, 82984759951505800177948409490056424416976194226431516409536911968648183416004050468⟩, ⟨17, 52, 111626781815964059102179085467119115371626029840304224341108301146154507295449808008⟩, ⟨18, 44, 152754505941514616607500097766967082527032850198238694106191683390503676659634390174⟩, ⟨19, 38, 60470549180295647992676608853921997642460455712946149996981112902289668959420643046⟩, ⟨20, 25, 60470549180295647992676608853921997642460455712946149996981112902289668959420643046⟩, ⟨20, 44, 104929742198378207437966249935956104991586143564432600739148163926960563169625417792⟩, ⟨21, 22, 220059945316420903315295235780759968383129220828878357255023783995813598328034487362⟩, ⟨21, 27, 164047213485419808319144253408699014909319879252078161047828058594653448583679369370⟩, ⟨22, 28, 55562942186255493056316649416598144214813632417963394780210268763348614481079638362⟩, ⟨22, 33, 19797789139266405825876857213589841943521129032222062352615798421897094831549730804⟩, ⟨22, 38, 92776934081761856327436875628629660043767253293129551352245729632826846525207025836⟩, ⟨22, 39, 190172148020100190463077716387260627532741605862777216286786329896659465612768063174⟩, ⟨22, 40, 24327387485856956680594411861682242165527223201251877481397266758032973378684919408⟩, ⟨22, 44, 220932317494268861186359508878516701132554096995579323389968928906676587461823751924⟩, ⟨22, 52, 137933526136361782352352365024585135067288460069027056909553109186247260315775261756⟩, ⟨22, 59, 114383583363013635987807161102778519968229591452254827963789054381785722105610⟩, ⟨25, 25, 71037477669136162809849911313335867442644379163064261122533537905324107205546951174⟩, ⟨25, 34, 40799908201570285110611483752556095592703760148523916402860244443635854588333960314⟩, ⟨25, 43, 39679034172734157526224291913728591656999934067928249131022148083356363701067517016⟩, ⟨25, 57, 545094865612034976567527614951847934457785349044668296504437519849183474611844⟩, ⟨27, 40, 86771704366321270795962134209878128300568681643516987320519840088272235088880638288⟩, ⟨27, 43, 19797789139266405825876857213589841943521129032222062352615798421897094831549730804⟩, ⟨27, 48, 60736998180615689278563928674604600624236334367616581848356256278293877227552252342⟩, ⟨27, 52, 24807769168593189940404109495575585408104753355969372891800193877525336005310247164⟩, ⟨27, 59, 231803604072156468714650743083470815387099298535834684404665664604577467216090⟩, ⟨28, 28, 153001336409033798453145088439147867741454248658121282385377787661415351287071185416⟩, ⟨28, 38, 22947774165316854037866273777255297245357961762171230479112286954191191476481001804⟩, ⟨28, 41, 32714203584323990592702641495581941966814432040142409646319292276903542433983381090⟩, ⟨28, 44, 334428035993757699834787340498343598708549953219728270422631882223752787438912768474⟩, ⟨28, 52, 28463288114789322806079688403502349290896911075267362514382267048835306778926555850⟩, ⟨28, 59, 81248602938393260271656087782690411895517126750099067335291114025298175806036⟩, ⟨33, 46, 93658978286502025994591419423928244414549513429742925194488507296703937579943966764⟩, ⟨33, 47, 19797789139266405825876857213589841943521129032222062352615798421897094831549730804⟩, ⟨37, 53, 224966824465808952185054497415158952049475434183192842183279115821475693017307276646⟩, ⟨41, 46, 99768287696041832779708429983370993811422663449219856556068490574192313207561335652⟩, ⟨44, 46, 115648797573184041845612547928350554077393474333297164941062458762014352004215947304⟩, ⟨44, 47, 15432149156028914628280689103124538093396594083310254456927482145678928342328375912⟩, ⟨44, 55, 281262814377454146014658693673242983818071932906366661929680717809735914017680⟩, ⟨44, 57, 1620254096318169347542255321553994409905500966975454964266804926762255341751170⟩, ⟨45, 52, 1818423311180604613855300466218528998696273127515894956005707277984768468662929180⟩, ⟨46, 46, 38089420763055024266752511667487491524727120104167766309687282445214192091319765464⟩, ⟨52, 54, 29540020185221400669770318933388746786948171967620117035505682543982975035816504978⟩, ⟨52, 57, 1402578143713662465645888098406961799938737535364737596143097311541821027500594⟩, ⟨52, 58, 17497897105323564985926057085111829986518167013174176005012974022192706814100⟩, ⟨52, 59, 558277829898493271966746619634676846913955967641814721871260302928600162332012⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨9246, 0⟩, 181597681503770292766862450279654853750619218534633587034435663195284525193284419350, leaf101_low0, leaf101_high0⟩, ⟨⟨3352, 6⟩, 62970463655415724429986925039837205634788697246054381212775239273770962111232943278, leaf101_low1, leaf101_high1⟩, ⟨⟨13831, 7⟩, 121981571358387235963866854989382549119170205123439991341369440649667236703454954054, leaf101_low2, leaf101_high2⟩, ⟨⟨2544, 3⟩, 163346216425393685138662037987006469216280363689151309514798282611505035851993804151, leaf101_low3, leaf101_high3⟩, ⟨⟨5799, 13⟩, 6824473117611075600920688982267441815892492028909483594407540277020648334018843326, leaf101_low4, leaf101_high4⟩, ⟨⟨7136, 0⟩, 48470963342872133936929311632959322947015531796478604440621543679905149903594182887, leaf101_low5, leaf101_high5⟩, ⟨⟨7104, 0⟩, 13707802850608758804685665413136703837251279608777345545295385176533671512357900307, leaf101_low6, leaf101_high6⟩, ⟨⟨11576, 2⟩, 91989933541973546715889006858437218827947446194333861686220552301594191287815647246, leaf101_low7, leaf101_high7⟩, ⟨⟨12935, 6⟩, 29376221585741546839828685712809261455413010580306611946374876337975648018097850164, leaf101_low8, leaf101_high8⟩, ⟨⟨4803, 2⟩, 23253852940767663179307468407420368719703403351729070957627445491449363095430469887, leaf101_low9, leaf101_high9⟩, ⟨⟨4801, 8⟩, 31222158440232157057683861174097943067520729221132554919561286665119630855097859440, leaf101_low10, leaf101_high10⟩, ⟨⟨4803, 8⟩, 65026781121858472207639407330946285248048143447975025953132750353612079905295091806, leaf101_low11, leaf101_high11⟩] }

def tree101 : ProofTree 46 := .leaf leaf101_data

theorem checked101 : CheckTree geSystem100 graph tree101 := by decide +kernel

def normal102 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta102 : ℤ := 20

def geSystem102 : LinearSystem 47 := leSystem100.append normal102 beta102

def leSystem102 : LinearSystem 47 := leSystem100.append (fun i => -normal102 i) (-beta102)

def leaf103_low0 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_high0 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf103_low1 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf103_high1 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_low2 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf103_high2 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_low3 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_high3 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf103_low4 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf103_high4 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf103_low5 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf103_high5 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_low6 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf103_high6 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_low7 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf103_high7 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_low8 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf103_high8 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf103_low9 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf103_high9 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf103_low10 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf103_high10 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf103_low11 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf103_high11 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf103_low12 : Dual 47 := { den := 1, massCoeff := -1, terms := 3, row := tab [27, 42, 46], coeff := tab [1, 1, 1] }

def leaf103_high12 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf103_low13 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf103_high13 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf103_data : Leaf 47 := {
  den := 54735818617717706721754309033491816176169379484432136713475897220718573696983674174764830384447739121325320823397415061503197460744
  productCount := 82
  products := tab [⟨4, 25, 664565801447052769859744112733715266451414435078384861347115377380030591889153703699275195961760796594639830281450951124868220400⟩, ⟨4, 36, 8921069902197578794596374134120546422123030440150674128189026966969401119749578623189617359352074741629803487660642677405501218800⟩, ⟨4, 45, 664565801447052769859744112733715266451414435078384861347115377380030591889153703699275195961760796594639830281450951124868220400⟩, ⟨5, 26, 134157000024739262364734439870041450847812272321973414523281312813348421624682097939292185281050642093302960391041569010501472300⟩, ⟨5, 46, 2720148828087816767947029332537392175810814349148978197920324549456857652252174951320820860181302674167660024480429054419822955600⟩, ⟨5, 57, 306706180105307534516655821735179284021152112943410452569773405026676104781656596169911347497356448243266488946907430115614240⟩, ⟨10, 33, 1828119748863637571241253585341075644558793557613374465881098596607828393691149373883950092552784388131924033933721655514416919200⟩, ⟨10, 52, 3043966714413699744655855238305086104170786037315554521640477916614295835447791989643798420330410928790412973887737925779224508000⟩, ⟨11, 27, 4811960967920318157785639689404563687552299525922211263780112143107354375636949095317029590740102151566383106773183310442602259200⟩, ⟨11, 41, 2089162443133344238351589750647973738393412485013937142194609756788021222246957861039359221170559617330824726700189318942160332000⟩, ⟨12, 58, 6929139969951158175150331635350923771243497405384505653547017439914205597582874078833852464617781281258679115318265332758000⟩, ⟨13, 56, 3230947750595803901950687760203498274584812225087526399769024950254807820794427192037953462185302963747046296084251120336243791225⟩, ⟨14, 14, 642693416948261671759040917420472547310067402434815887970631416373927467978907584648507376845424602435236099877240236668703726400⟩, ⟨14, 48, 3051713680278054679841219002310693785833509055808021585881900895028196124644014128213365296499913538293211824980561242402581533600⟩, ⟨15, 15, 679482074608058719176972225107299596569885053746601900868260662966366074766665742942180557726921321057390993870213298491808836256⟩, ⟨15, 20, 14997126457311004207985010566078270065987256745326058368981356453589161435559159372668147621266539960066503663107646911507270645900⟩, ⟨15, 25, 461518178837214325841582221475353389088595338173399267499989676457387487545280741646131632332788043626202426977613492042871844000⟩, ⟨15, 27, 10788364122908415845591655609573442136859621957074389310104353600167984802572984572375680157111235673244280626173915967925501709600⟩, ⟨15, 43, 9554737787959508601868339701272018458757855909134106567238622538555012350406316885982173607188440317530069568743301569906242882400⟩, ⟨15, 44, 1353895378341538280260358870207909482760960599828820041973467948391954389258275871783104173719719554128880759282030816586544893600⟩, ⟨15, 52, 4226722471821901084541440267720224860687830664661401785752801206783486951572995826967661127001441079078579755949417772686069552000⟩, ⟨15, 55, 13751593049951715089731342862913038764994427654190550758427836141288240358157109436250316302494989501252764063126360045144000⟩, ⟨15, 56, 2048943273105108734297762354378814885675678340917412149082841868422048621176962950345553375201500715606808849608634872160386122400⟩, ⟨16, 22, 18412230222907508032350260808505444973674137959896204963963510907334428499563077197668222599426145440463798978546119727368092308100⟩, ⟨16, 57, 34459887497480478407969213196177366341393098269641577890229150291251513212450595909240578222840689617636478739959638077296000⟩, ⟨16, 59, 6611438706428289236324685823034071912733701244800686475440921556845544393422089158982196782326880248331839545863252367398400⟩, ⟨16, 60, 4811960967920318157785639689404563687552299525922211263780112143107354375636949095317029590740102151566383106773183310442602259200⟩, ⟨17, 17, 14989675809455625537674566262951545898445522888138412442051089732037175317291617604696527586644082151510460139454072112191941455200⟩, ⟨20, 20, 2590249225882387949816740667179480266431483773449409487881635708416131916399839659340953973346711276481406099505240953846593806400⟩, ⟨21, 21, 1176375413617688399193170764777000636005595348704434390813500866843722695813900166001176481807038247230277286058488397796255640800⟩, ⟨21, 27, 7660827311757524775034490773268573882895762860868550843122546690307068490016329454740270993979995286431369048536718561427256487200⟩, ⟨21, 56, 985712873063126614154447113282423202415705424602974155861736425501466792784740499265816310497211073685539547957907121458515054950⟩, ⟨22, 25, 1222531200225441237549092723120296510466967468387851135797942196764076581221468539190950918865696003481713068497450886739351487680⟩, ⟨22, 26, 1256855476695605488973861112904177082569630473188637270390327798572816441397710584597731609521668472424055289082547879593217008000⟩, ⟨22, 28, 3387573498996022025574662468640264908704367215113804265096015429736407050275360336239065212699363444649135338603759749086017632800⟩, ⟨22, 40, 3387573498996022025574662468640264908704367215113804265096015429736407050275360336239065212699363444649135338603759749086017632800⟩, ⟨22, 56, 24809817274416331736360836731945443333506531969299549123903325108212455199078776122614499788059693346270503024273465185476441586400⟩, ⟨22, 59, 19512821674178228930319825034915776314526982106365412772768715281330757165711989686034984668206164302713936050977413594627200⟩, ⟨22, 60, 5479084685695056961442607754452143337928669380116631944494371934719334937224253849772894053520386583990751535489986001630090160000⟩, ⟨23, 60, 5821264450113353871826349934449538641219103857799543611574463582282013639064492332444087496035662721023438352211576264774728582400⟩, ⟨25, 25, 157061853687499624231884222286877796114511928572066436515061049147334737511822943928927436426595873670208343872438910061074894400⟩, ⟨25, 34, 4866699540646399182854592442147528781801390799295018844840372310007241905799137193027879691994598606480906554771256917661287719000⟩, ⟨25, 44, 5433845754028664360380817700111509418358846710416395346599152059907245513166300567381306720051852641493394482860395560309125008800⟩, ⟨25, 45, 314123707374999248463768444573755592229023857144132873030122098294669475023645887857854872853191747340416687744877820122149788800⟩, ⟨26, 37, 314123707374999248463768444573755592229023857144132873030122098294669475023645887857854872853191747340416687744877820122149788800⟩, ⟨26, 60, 2863116775912589303882455615195715394093618217923715701949166725148875853503984711713632606490360780181997948530044069713348344224⟩, ⟨27, 40, 664565801447052769859744112733715266451414435078384861347115377380030591889153703699275195961760796594639830281450951124868220400⟩, ⟨27, 46, 6733668278951833767997535685949656646207853980321413478289130741062681800621071731890806785702234907893822645303338581954622010400⟩, ⟨27, 48, 10788364122908415845591655609573442136859621957074389310104353600167984802572984572375680157111235673244280626173915967925501709600⟩, ⟨27, 56, 4736774077796563186570239069257617379934294845829676712783547890871301963517621765702701003384788055448158370729852321216936598900⟩, ⟨27, 57, 52683534120395806633246813655239067849416680077734378233883432629328103324049970726840472774488386308608227401588243068524000⟩, ⟨28, 28, 9383323887444620407681997394338899190726984075548311964371218679059341032492050735868207701943199195554447058207707455363074405440⟩, ⟨28, 44, 8821398722894876517129486762181219626685209599865982405958851554289605065773019956441489847489533369664792809015171914222881486400⟩, ⟨28, 52, 2317453984298318548268235243561522481580757155755379467007004613275744509032814949886805329612987704547217267400089038874952852150⟩, ⟨33, 41, 664565801447052769859744112733715266451414435078384861347115377380030591889153703699275195961760796594639830281450951124868220400⟩, ⟨33, 47, 1620717674592274049779079855011429425047056468858725933729438847661662762453763810367545969155734271102943973714655617009772833600⟩, ⟨33, 59, 12486301020059869738938030809407972055323916310650423987846143128163330149724670398238860231857611422017313075207511518026240⟩, ⟨34, 58, 2265066233239536490556318934579785225126104032229040316987235557392050365678765344813056461161180943232502187361454007339840⟩, ⟨37, 37, 483320582870583832625268445624520193782846861875188990070629365367294975919384511781291051608553306614283512931964328090813251200⟩, ⟨38, 47, 461518178837214325841582221475353389088595338173399267499989676457387487545280741646131632332788043626202426977613492042871844000⟩, ⟨38, 57, 296420958840142185544372609954977396169622400270726087869514564198701809179756648710298440213547050955513042381511134962618400⟩, ⟨40, 41, 2722910400502119119995706519677024046040063906863850257004507620065443294538725382743481592019050189572906379835231520464919222560⟩, ⟨41, 44, 22778876967615179876880458613543745367732808140717510370824947784149391149761571336692257264244732803232403872249655674795268278450⟩, ⟨41, 52, 2479333547495529782517600937528570924379081158173334462130606561540069785008062186306640246448406291508288856843499937392682261600⟩, ⟨41, 58, 6005472692389578251306832152781605445541744435226099046720641360125783761020493318926993868437436021014425642499819201074800⟩, ⟨41, 60, 1963273171093745302898552778585972451431399107150830456438263114341684218897786799111592955332448420877604298405486375763436180000⟩, ⟨42, 42, 9441804595227246710986810807934497476797055749521371407655397967167672269325032957985601035027284272969442606821386371952590952800⟩, ⟨42, 60, 1048372040515906009930868324468307789286532999032195473169835420291408230276749620186888125301113485390407811442897422348192956925⟩, ⟨44, 44, 1658668363942230880145807620211421574118406275980762215924205322055944121905160483613067018020262484062654783016513944129836384800⟩, ⟨44, 55, 6987644727050543027347323646608471105507596033250318440648471899530510455192866974228132569557672975975466035413425703856800⟩, ⟨44, 57, 284744353200392241899835821379797570838495750970429145610975226413193962606149795756254083383232951339908013378178419909704400⟩, ⟨44, 60, 16918417312210754977487237726156500056007744015003774602426894284970630043432636932853283583806677337439078786768442230124331124960⟩, ⟨45, 59, 18342008192086701551958055843417376965868621355049476084263403484760475121352502022319537835403122631657852488539054123875200⟩, ⟨47, 52, 2137401168475642169831354811104361587021851211323257252778390219763092680010215292126176344104209211211468557401585880466121928800⟩, ⟨48, 55, 2221179771923411443151793226155983047967622065194365818905030898368020349537044049681170438261526622163943052977021451142000⟩, ⟨52, 57, 8612499859485077960786566626648633022483038333675126066682809154571038165866418661965148818391460733704841601866526474985600⟩, ⟨52, 58, 3761210865946358458177098083562161769263155075608605239179835185507417948899569847241121001412712096457505473122296602762400⟩, ⟨55, 57, 58400856741893081411031178425792852734751498817368437366768783370462281598319970767329661063632666573117641768966156400⟩, ⟨56, 56, 1128578474434919980305394875607771380327987775409590786092758260367961979852995792973839414323065195341600161640102271263600014400⟩, ⟨56, 57, 364433290438907122197457767770050922430893804197045767595180559539908056305041984213972767156396646448780654221409438487572800⟩, ⟨58, 59, 1591531505584513128633929986475352257749716547512842243939847698517620593024912372745584253238906952638059538545664240⟩, ⟨60, 60, 2744875965107939598117398451146334817346389146977013578564835355968686290232433720669411790883089243537313667469806261524596495200⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨11576, 2⟩, 2502586382642029475671341626274442632931288249926425523909088217451348282405558666365788103390478097290312667927612480767994639200, leaf103_low0, leaf103_high0⟩, ⟨⟨13831, 7⟩, 3330667013243354545780731949196069268809520753949888766534368666217963569703933049183988765232421451923746516068751880922025071200, leaf103_low1, leaf103_high1⟩, ⟨⟨12935, 10⟩, 1068765389318424918587675202981418085415207391217729628670826860236884496959810520821808873536068713580120655165452499564831812800, leaf103_low2, leaf103_high2⟩, ⟨⟨11544, 2⟩, 4799132872922900248004813043313141568717000149223958923325722033721108466460191825809371632707915860285548554652046269626848876400, leaf103_low3, leaf103_high3⟩, ⟨⟨5767, 13⟩, 1648153825977462380113187603601523497578828423201169428501547919063513414317806058994283708872748934242923215453810210728062461600, leaf103_low4, leaf103_high4⟩, ⟨⟨7104, 0⟩, 4674429025655377934956366929686733527060963141400329881240942271248569798096361362909552505329830636903845297591993842547720720800, leaf103_low5, leaf103_high5⟩, ⟨⟨4803, 2⟩, 3585650727933940285021084120162926049932437096605471260894973269738585087059685163104718406602626252311915486815111026280675714200, leaf103_low6, leaf103_high6⟩, ⟨⟨4835, 2⟩, 352567188470812360997176498982137919136279594894461533819637846234113726395299812941907965183050962795926620544573012278805801600, leaf103_low7, leaf103_high7⟩, ⟨⟨4803, 11⟩, 7709303663393467471100232600982663654353155930614810299366024736316360003221168444962142478122346756910930681626050726237267704000, leaf103_low8, leaf103_high8⟩, ⟨⟨3384, 6⟩, 1695052057086770138161909206719285015099068091066791838725123374281687412321144649060063326802642435325964629869779411291394086144, leaf103_low9, leaf103_high9⟩, ⟨⟨13831, 3⟩, 1239666773747764891258800468764285462189540579086667231065303280770034892504031093153320123224203145754144428421749968696341130800, leaf103_low10, leaf103_high10⟩, ⟨⟨9246, 0⟩, 9266826638277700741220934221271486221090418810502001093481734022773051245406934981811153204515010492223635638749146753321320660000, leaf103_low11, leaf103_high11⟩, ⟨⟨9278, 0⟩, 271642957866469573423382885692193111394081424850447410052103104852834521205311642477574251090167056943263562479131315912082385600, leaf103_low12, leaf103_high12⟩, ⟨⟨2544, 3⟩, 12591374101181231757456672675863510162461589847891983893888501617812518780926436903169157039838228324833042868032205663327826396400, leaf103_low13, leaf103_high13⟩] }

def tree103 : ProofTree 47 := .leaf leaf103_data

theorem checked103 : CheckTree geSystem102 graph tree103 := by decide +kernel

def leaf104_low0 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf104_high0 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf104_low1 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf104_high1 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf104_low2 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf104_high2 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf104_low3 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf104_high3 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf104_low4 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_high4 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [46], coeff := tab [1] }

def leaf104_low5 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_high5 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf104_low6 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf104_high6 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf104_low7 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf104_high7 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf104_low8 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf104_high8 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_low9 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf104_high9 : Dual 47 := { den := 878739, massCoeff := 878739, terms := 2, row := tab [0, 44], coeff := tab [878739, 1] }

def leaf104_low10 : Dual 47 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf104_high10 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_low11 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf104_high11 : Dual 47 := { den := 878739, massCoeff := 878739, terms := 4, row := tab [14, 30, 34, 44], coeff := tab [878739, 878739, 878739, 1] }

def leaf104_low12 : Dual 47 := { den := 1, massCoeff := 0, terms := 1, row := tab [46], coeff := tab [1] }

def leaf104_high12 : Dual 47 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf104_data : Leaf 47 := {
  den := 29121248401658189327266953014031418967523665924673172313645764855473671477004848353587292210652063394188126621313695433743218583688338043810
  productCount := 81
  products := tab [⟨1, 25, 320658087048258918495194596846982888348484106986917073596141191071897780124959912209019250193358613534109614487176093858695899596458967200⟩, ⟨4, 14, 5124398980651438565214465662214425331199984603229471875702047227902403892367628967682098895306194089638546898080470397330599044702053389600⟩, ⟨4, 16, 2355089255758935995756873874877289280917157131310104360126161825788625177708386472421056412985238690212063658048893499755624853985133667200⟩, ⟨4, 26, 1611895818322093221620426378313330621235167508620916587667955635093052074864986341647820685725420605101855945350665470135041279923830132000⟩, ⟨4, 32, 1139394558497872416111285665498966501270489714187428111911971094878970603590792800302494806158344875750556247062603117899828949230392852800⟩, ⟨4, 42, 1459322160685814909997112077470754782922261898116709560995599032662195252633890752516345453780364089028740404866471077082169889285160242000⟩, ⟨4, 43, 472424313226266642165152389287043366316433026474141176795073285403093053073600477420767221447836676381339625852485499705859143764465934400⟩, ⟨5, 20, 4128347221025703380124652693575419192624527358605857119935272325179574241295330280383830910796626413117831306265931716230921817061620621600⟩, ⟨5, 21, 4333388737248427236729544463321297368347308113880428756288330539490880822562803725138952135547500847000501106498393268410909103079305522400⟩, ⟨5, 34, 1631599807951836975772662490238383219661132204821376009452691255759724358292877515943006269659585339154034829572269530211394925450912605600⟩, ⟨5, 40, 1855601610012923787594073851549433664445755470045700161910947800468195795590130353770386726115982680116822288540224254696420733082664960800⟩, ⟨5, 44, 7320354379015790943325432902433002928886444231065163740511208105249887941020577195486432779760986266521483945299447377322394935294033967200⟩, ⟨5, 45, 691434267691795481564739695054889587712329302813460215957753408833676993380166859960103342563967665521811018643437227273010724079058232600⟩, ⟨5, 48, 435462945061968611149294004758043711755494474603133602749424027025761607265705967438314672480088706773934416139594110810313955747646570240⟩, ⟨5, 58, 1763974299022975793542971347950078090332781813965687714508188543814872711122421720839472725675032321363720302465646615126230760888800⟩, ⟨10, 41, 1035434113814014253177210189091348381285286861834117677648630464261255377276234189242214887897099813884688500598590441260079850333292955904⟩, ⟨10, 60, 2825467951146290271900325488424572484764151028709417036582536272377736558719602666344522433897819227524370495018204346327119767998787283200⟩, ⟨11, 57, 189551801288466649402594355027726709785797244045378968393038202373257967137252992383870707503261862800823631084636278246883268959798400⟩, ⟨11, 59, 2818428754940700848471624250159252470866624897430951435522443503560025994451060889219666080216367055290229088610786237183643358985600⟩, ⟨12, 15, 3901911642130016946715589866980265039769922916838127277903846418631568976868161926372317132700468048646344533505717655483756788939798822800⟩, ⟨12, 22, 1855601610012923787594073851549433664445755470045700161910947800468195795590130353770386726115982680116822288540224254696420733082664960800⟩, ⟨12, 57, 18957427897123775986750190416332344137096737389670721244694799134529021286435633481208108534092826625772791342731259487100340637706200⟩, ⟨12, 60, 616485154709074766414102588641207296065143702389894912662522548341032214923161106876192709842968324168996114582704112267373650809577774275⟩, ⟨14, 14, 3896313490563115918097633497013291919196364921261601987691645778145727414491019656750549102380955182005531987546598978790092862413342870400⟩, ⟨14, 42, 4524032152370259034425889425717407568694395721555317399448587965956295195853916741191390279874481247007753576110739485829631290518727903400⟩, ⟨14, 57, 173118229246827154291927610403146257738007927279562418477873043963303592392324784685006256645105243686233096485295740574015169122564000⟩, ⟨15, 15, 962440424287413301693902061422195490333805418615801013006289643952859309235305632990997980154886887239565870425795352850354071971577607600⟩, ⟨15, 25, 1616203042502604467639144886621259356708149456742616878652474324354349027994121968048935108934964380613947235646566528945268522809546430400⟩, ⟨15, 27, 5045664899534868920896966763687118783134853758536576116349275457529780548358119812550632709070760456697445968826018928332875741263172224960⟩, ⟨15, 33, 796034199116696606941477081590729108619098669405500492497523420701990181846763186490313268030230494729117013558141854043911046668533878400⟩, ⟨15, 43, 1349036137710856938618344090772338336644350329806535493915322923603221696224700888551979366784363428210791286656018512971025484762031985600⟩, ⟨15, 44, 4450897186836988124328892051907406387893905041999823532468867306799883240202152969586485940059858643199739051426801159892537566252555692000⟩, ⟨15, 45, 4168984721409057387792451550815165850964444470016315912637906869262422966401679761948917838112007145377824752410114145073479397394574269824⟩, ⟨15, 60, 2472587359048795828636616312393844896347530536809066388252920625152172333707988482565430599046730098014733742585077409848657661468063957200⟩, ⟨16, 22, 8693010283886313692719115393490797977208565071368525278766487106670987309222115394757401111076397691196078829652345122519327101678765488000⟩, ⟨16, 58, 13836637413469925794370395970449349923170059131395149683070940160829952623743877513196420661485364571285951164592932594836094545529920⟩, ⟨16, 59, 41971276166163866213276088450210763909787513052030530043767540408265870373686407210419441855341038578478611339549194490252889742291600⟩, ⟨17, 17, 4475254626103165723991143704243648000961603154224575987053170366830732108077264974383459391593116539688137241590511303051987660474491408800⟩, ⟨17, 22, 743242294573574616187237592227693516148806549605406395643956032206092534442772511129490094995743050859803955621087976252522514377871248800⟩, ⟨17, 27, 2598776565182811363781383840731238555391221946532480391736228035301379145722831872605952720607878469887751650124414985446066553493993147200⟩, ⟨17, 38, 189511395559777554472509999359181170652811451122025334168336649505517185374581908280502996022381337953406924594373250501777087574558770400⟩, ⟨17, 52, 927767292244857903842411784473442686771108803192074467804635703596921300435563820006851835394525275715262926421303382102505175630494794560⟩, ⟨17, 60, 6979935320799828224542800828249714534557067684685346844863535718903998302174614400695287860377771066811962660285140920994288276800323050960⟩, ⟨19, 19, 927767292244857903842411784473442686771108803192074467804635703596921300435563820006851835394525275715262926421303382102505175630494794560⟩, ⟨20, 59, 6893816651801418717785365807620632799985540598197751125113883734361817457842141908539478781963337731895698427253660037994972624921900⟩, ⟨22, 22, 5089718363511455197205543328134837482331393189083247368171477451013941128165272788335887371250946720277776244496449635248027642685612333920⟩, ⟨22, 27, 135764962475613756972536301017222252790902997618109835356026721712577191076429308030010693343151199372992373330234760654730749606638062400⟩, ⟨22, 44, 1689272238016243303969754958558552292922875003149924016970889865243378492246063029422592069630356726624610022256527595687551458220299825600⟩, ⟨22, 58, 1123396542399774702992025748460093006681461479792067978298399195231541726592930674000183495687741463948189705789517462067408411009600⟩, ⟨22, 59, 6569919911955940176795958955914139564457300408391547066484967729202396962140959123104056897652175089547910481697726782407602112607200⟩, ⟨22, 60, 5124398980651438565214465662214425331199984603229471875702047227902403892367628967682098895306194089638546898080470397330599044702053389600⟩, ⟨25, 53, 1353641488301141434940369790230131167430906583663478276762696076472197081630755280377110386580300871637881873034432384342048485242566560600⟩, ⟨25, 58, 2346573026143131879603840119298939615819723575491133298768643784822158277349084383020259065837189157302957751906923742194220177779680⟩, ⟨27, 27, 2355089255758935995756873874877289280917157131310104360126161825788625177708386472421056412985238690212063658048893499755624853985133667200⟩, ⟨27, 38, 835027511140334075142911442815603533294586178898481998103734245371980142964704991324366845078306301519910081127895517145225685752655609600⟩, ⟨27, 41, 1855601610012923787594073851549433664445755470045700161910947800468195795590130353770386726115982680116822288540224254696420733082664960800⟩, ⟨27, 46, 8129177925571848354685609551055844742233625300729680043115787204021555455832503640910246195004940041274494077975386777134247593441801224000⟩, ⟨27, 60, 3268749275114394485476524512756488831225873702856430168597398468171692676988111758130716642277196478781382702782539977192216364253699063600⟩, ⟨28, 28, 4071593032432770760870770758535803180403612202202235375241160905155152844232861637957278083649963898639441715486301460514212127850207404000⟩, ⟨28, 44, 2585759318067202624610118239679540853919316262495135576005722911569455977641250772807387069939536926049372210828903530985188490870532354400⟩, ⟨28, 52, 1598135732068124133143178836059436335444135590864396568017131623573965044957602311902046606700935307253425467768403691731449464119602313800⟩, ⟨28, 58, 1081025826733320407364395827264350456990111760370756545885513598673369408668426662850329480050181388345658595581350136790656004070400⟩, ⟨37, 58, 2585969831994679463369999246905436182847181737696627068892173417594815439065959864820350363722982301465370661286194157880258857276000⟩, ⟨37, 59, 9123453162584307079895973974227632720592194756360575823655327975614964953956883668365923118453930810190502182091905711416587750041568⟩, ⟨38, 44, 571011459823904919031549736631258298502915548805579601644465329555839362468511501420339092590312397362879687830105022753720505698507144800⟩, ⟨38, 58, 130730564105693703109525678814882618134529047944244597080089847176846078637047159301796501470565574700085192586945819057154035995200⟩, ⟨41, 44, 5931512906587949747878650393030960435737034400230720131928887705545688395899899841747964120085380068802625076281802604457666013795780966720⟩, ⟨42, 42, 1206219474302568379255995597499166938257638171145514306432391258292512736102121929035864237010304886736970701510931911970877044582053554400⟩, ⟨44, 47, 2457297072168581850841337017423924850110392406619343456268910942451251260030560267333128913714504158848873629674617126643928280357848520800⟩, ⟨44, 52, 425849941353485895745688948691253376723771663507423257469381904944343641526010264838790571864316219855555942667446153077296620110360221600⟩, ⟨44, 55, 4721945415020456272878791909589460927879874723272823806176796771649876959460854804569263207831685104974885170114160206391449073785000⟩, ⟨45, 52, 927767292244857903842411784473442686771108803192074467804635703596921300435563820006851835394525275715262926421303382102505175630494794560⟩, ⟨46, 47, 2027872889854073291218209167419913888861381589422554955155173105306182941369337078674286434986828616662007658492530508889069056196410647800⟩, ⟨47, 47, 2117933414619574608771566295868667143538086762842513431554016858716204180792297205268166816153158710218681023951662266213799693863553773440⟩, ⟨52, 57, 6480862478199304624958525753482600459397089367362603328495739199924932792727231461299181488927837979399025306243115829241713090430500⟩, ⟨52, 58, 4838875536312158398593259374195284049024871809582889126155251993693653044422678688438827192161737925386650260336320307469493529876320⟩, ⟨52, 60, 5931512906587949747878650393030960435737034400230720131928887705545688395899899841747964120085380068802625076281802604457666013795780966720⟩, ⟨53, 58, 38048447762104883740832100550600164979452484103175666314354507760425351245110740393806444457851174726144197842469305546485129879200⟩, ⟨58, 59, 7382051856934679384523848448080556411594368526993592894620611262122135049255289500325591600321634128662938038323466358624403600⟩, ⟨58, 60, 1894675311981164657052248040156114734939696567974285160991733447123207034369120289198905263790308196217533591058248357538964135519200⟩, ⟨59, 60, 2818428754940700848471624250159252470866624897430951435522443503560025994451060889219666080216367055290229088610786237183643358985600⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 832045270029118596303115330519833520675676942545273133824792337352794499596973902069636963488740921871624687981010176012564165446396125280, leaf104_low0, leaf104_high0⟩, ⟨⟨13831, 7⟩, 2811373362302395257089761271610730748366813712971733448533679026938859374776660452348226898491100929092648080518713800552470905105764685600, leaf104_low1, leaf104_high1⟩, ⟨⟨3384, 6⟩, 4994466990280329304985718672645438679517585868840359840241167724215323183596611153584232432551149333134422599358306465510774344038393628000, leaf104_low2, leaf104_high2⟩, ⟨⟨12935, 10⟩, 345770791634792028806703600413914985505063637073563373555157765522599297325919233709677629945848799986229256878651986073822839202658020400, leaf104_low3, leaf104_high3⟩, ⟨⟨9278, 8⟩, 2817261224894928037380711276963794761961940767783129500985167537370714573482625483076927600407396705929890109508002887211584368746707858000, leaf104_low4, leaf104_high4⟩, ⟨⟨9246, 0⟩, 4744192548885291996338972145843108137868998140639800194400583357959325194935614513337632891203732817843843635875329538432294652365977906950, leaf104_low5, leaf104_high5⟩, ⟨⟨2544, 3⟩, 3304576958980896552693224007738345897719000622874843652070097226365708650881598476304941131586488767717090959357203535936425054255190284800, leaf104_low6, leaf104_high6⟩, ⟨⟨4803, 2⟩, 2657697998442524448385679065446846876721337030071794767265598825136596022984508871659325834832968575687034197531576193282850586717129371040, leaf104_low7, leaf104_high7⟩, ⟨⟨7136, 0⟩, 634529936432756727685288640820744600056565558248402103203540027912394887880719776234298831100932010372282588884600650284810974795703467100, leaf104_low8, leaf104_high8⟩, ⟨⟨6851, 2⟩, 2412090833316737748878728281405982024585043257681751408158741422426788094791227372666523318396652975526831166167170914299049651344602908640, leaf104_low9, leaf104_high9⟩, ⟨⟨7104, 0⟩, 164528725711972603788751619029345611433043463215167003863659501736428290880757551256707874136191707714728045645962464183275399947027482400, leaf104_low10, leaf104_high10⟩, ⟨⟨6851, 8⟩, 1637769248563467184287327188369443836830857953691926027915232720272635921878050562949021791049894257462600440314114933451795896836491494400, leaf104_low11, leaf104_high11⟩, ⟨⟨6849, 8⟩, 1764944512182978840642971913223889286281738969035427859628347382263503483993581004390139013460965591848900853293051888511499744886294811200, leaf104_low12, leaf104_high12⟩] }

def tree104 : ProofTree 47 := .leaf leaf104_data

theorem checked104 : CheckTree leSystem102 graph tree104 := by decide +kernel

def tree102 : ProofTree 46 := .split normal102 beta102 tree103 tree104

theorem checked102 : CheckTree leSystem100 graph tree102 := ⟨checked103, checked104⟩

def tree100 : ProofTree 45 := .split normal100 beta100 tree101 tree102

theorem checked100 : CheckTree leSystem98 graph tree100 := ⟨checked101, checked102⟩

def tree98 : ProofTree 44 := .split normal98 beta98 tree99 tree100

theorem checked98 : CheckTree geSystem97 graph tree98 := ⟨checked99, checked100⟩

def normal105 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 423183]

def beta105 : ℤ := 940900

def geSystem105 : LinearSystem 45 := leSystem97.append normal105 beta105

def leSystem105 : LinearSystem 45 := leSystem97.append (fun i => -normal105 i) (-beta105)

def leaf106_low0 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf106_high0 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf106_low1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_high1 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf106_low2 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_high2 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf106_low3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf106_high3 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf106_low4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf106_high4 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf106_low5 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf106_high5 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_low6 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf106_high6 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf106_low7 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf106_high7 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf106_low8 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf106_high8 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf106_low9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf106_high9 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf106_low10 : Dual 45 := { den := 423183, massCoeff := -423183, terms := 2, row := tab [22, 44], coeff := tab [423183, 1] }

def leaf106_high10 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf106_low11 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf106_high11 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_low12 : Dual 45 := { den := 1, massCoeff := 0, terms := 3, row := tab [27, 30, 39], coeff := tab [1, 1, 1] }

def leaf106_high12 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf106_low13 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf106_high13 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf106_low14 : Dual 45 := { den := 2, massCoeff := -1, terms := 4, row := tab [8, 30, 39, 42], coeff := tab [1, 1, 1, 1] }

def leaf106_high14 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_low15 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf106_high15 : Dual 45 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf106_low16 : Dual 45 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf106_high16 : Dual 45 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf106_data : Leaf 45 := {
  den := 22426348619947217655294974810676191994658187190028023891675673512523012533771702359947691163924
  productCount := 70
  products := tab [⟨4, 20, 1381671963773132715115347103666493496631189464510318980881319931322468338519420955566981426342⟩, ⟨4, 23, 1086474354047325229397468636333399890734665641217518835750774132826623512655446825560664608780⟩, ⟨4, 32, 1086474354047325229397468636333399890734665641217518835750774132826623512655446825560664608780⟩, ⟨5, 29, 779407219526896260574741739851358885022687427425464632488280820677557504510925513570082735592⟩, ⟨5, 42, 1735740583380899019480316630306983520412219326814259299933978090549079048504170070426164145546⟩, ⟨7, 25, 748329043124105685380236944607430902756348097485687700844202590866325507516971596503116014692⟩, ⟨10, 41, 3758843271243037627318759278355701927812152929206155399697099295803979708589255970106998514582⟩, ⟨10, 52, 2002506840094454668396003205825802118406394608848036403390059590813530808562658964405509511258⟩, ⟨11, 28, 1052544015719994679283281797803645234030244465840501493908814379803504137323235490957255597770⟩, ⟨12, 28, 1121175945049629561298841878793756627791225651376737860304022019225319940264159028045068386164⟩, ⟨14, 23, 1481695611005035451934875521367015060041947844638033125569125160787620031583603488667227168478⟩, ⟨14, 50, 242179029004640663156041455246347339481609418616560051530156843180815057842697747415438313050⟩, ⟨14, 55, 1064953923793965762311497680271853138654991076859141064736185145301704904576262679966910⟩, ⟨14, 58, 2277888976660759767834006623640478547487612142700411901957383872787275853971943079921104⟩, ⟨15, 15, 5879230064927192756464652734996739762152122892076969814571107623127888626522110678721434140150⟩, ⟨15, 27, 8159677464989548169278586653954001357897832823010995810792476225413075998942116094797348238998⟩, ⟨15, 43, 1021172184822411799143241146145153360964840041156915163716408049832558909597755146024723127286⟩, ⟨15, 47, 2053904205512067185720569659024034897541363941115638151845964548842985994025464446099059015504⟩, ⟨15, 55, 4548607155299429656993682102353158063819964653409622876225814181452267989997553621307472⟩, ⟨15, 57, 19266373898151079317513662996414033355049412499593617563207686621223265972871606121183954⟩, ⟨15, 58, 5267375945084175987710760946900479468328002015052463052361023758895733095024790810911216⟩, ⟨16, 44, 5997358697132172339375102985215578866034133106800955925085083843045027261043576951773659087398⟩, ⟨16, 53, 3565250612105057802801737980261670567706152313170354438177024080260913651242669114785950709862⟩, ⟨17, 17, 4917975645922053398365167710373397245373355816938654564217047059381850361937171382148817343116⟩, ⟨17, 19, 1052544015719994679283281797803645234030244465840501493908814379803504137323235490957255597770⟩, ⟨17, 25, 895329609753430773917785109446060886911881762767306587668214582551836972481238545403022185596⟩, ⟨17, 36, 749767388539048494059053375804966650898881790605327416777268992777954555537819741731883726232⟩, ⟨17, 46, 607118540158467816789294365920517952054140626166057205120534942546305866034825990677080179208⟩, ⟨17, 47, 2040031337911510167929292652776732929099763042792260096449833275072945878429503989219153920830⟩, ⟨17, 52, 1886878104362712459998495692645664007316265368250003846758453929098964571323872360438135810838⟩, ⟨17, 55, 2803474169482810160166392238089574695060226882601519417966176369083404138134652638484926⟩, ⟨19, 27, 2468146317820457944512815739999893387365855105727837816632094064149091851174867781127646035122⟩, ⟨19, 42, 647361522362317671219661626524996286755926942228530772719485611492159597582966619186346955410⟩, ⟨19, 58, 6255331329637480675543646646243471219670694874223012979184816539462246225543866317636186⟩, ⟨20, 53, 846453073321832532178990657111683860090686420908930773733163845489516001768764218716712131764⟩, ⟨22, 22, 1479528850144184073832047632077542343578582858457884421069372635949173316072762236217754722812⟩, ⟨22, 28, 1348245833460120807588634039932492562917791503256004494386100989612087496320445763513818700510⟩, ⟨22, 39, 3609999301023800251348795684215226046853327891270746768229394294207863767769757832339857848972⟩, ⟨22, 44, 14263049904433449421064775390423398384120782873918580654811339820616339648196728794515297481998⟩, ⟨22, 46, 8127006395030651147325629295141977253290427209253423606470910460387048810699524616727896998222⟩, ⟨22, 52, 5874339918763096723878469974593409309229636932597149506045984251844553016948697330372285675908⟩, ⟨22, 55, 6977703261403981486332887702953086830688317538678163164499988504251438355915274072192712⟩, ⟨22, 58, 14232540744415402810042489741090123797427208545745865268095724183623203918794786393369156⟩, ⟨25, 34, 477986600700806236063311510839076858327988627417447755536942020204646046437730438721830596280⟩, ⟨25, 36, 873422795454897482710439626446832650883668180385574027395517291013178040786459293124310783516⟩, ⟨25, 41, 120539916245745971744632328410212396111653066191166893305912352066983398967873739452657333558⟩, ⟨25, 42, 1628696177634360540472423686205645044197481509919652012393137152473131496547870437567133339382⟩, ⟨27, 40, 1086474354047325229397468636333399890734665641217518835750774132826623512655446825560664608780⟩, ⟨27, 41, 2468146317820457944512815739999893387365855105727837816632094064149091851174867781127646035122⟩, ⟨27, 47, 5021787322720634247269384334240381784774354315990821320632717202645080364416378997057737261620⟩, ⟨27, 52, 3554620671867783173910284376333293278100520746945356652382868196975715363830314606688310643902⟩, ⟨27, 55, 7249093661327027274083980687499956315903067078886366246482523335613483049576790782010942⟩, ⟨27, 58, 13665359924946065201446497040008757034953339745939190467790394604370002559367109462008604⟩, ⟨28, 28, 4120794333999889061689026844227982363810454106162582414194177469149383704527523456543444454314⟩, ⟨28, 40, 261771479412795578191165403599092672183125862038485658635326856785463983664998937953154091730⟩, ⟨28, 58, 1201015088787203721333105245767577728187382962275764748314092580064157345009042571281622⟩, ⟨40, 44, 4376873248147735766952307004539823152257200301673518349586624320321744188968576936789796974448⟩, ⟨41, 44, 1575079432377550212683462898724245277252865491762720727958506537584226485307028827283422497752⟩, ⟨41, 52, 647361522362317671219661626524996286755926942228530772719485611492159597582966619186346955410⟩, ⟨42, 53, 4435903952234963597918328998838661931135830713785078075439860892095025821536409718120773793804⟩, ⟨44, 46, 3679054009311391513032734309733974222242175136443093669318786985629885016534062592109480136274⟩, ⟨44, 56, 77670216107492346342351236607211798556530221192282191116087641279348303556602421713132087480⟩, ⟨44, 57, 100735095036845398607296087311631110761195654649670940934536462460742822666565933833855020⟩, ⟨46, 47, 1668513820180044495698975087618231351136394213477554488335702401252327844782943114131169599438⟩, ⟨46, 57, 100735095036845398607296087311631110761195654649670940934536462460742822666565933833855020⟩, ⟨47, 52, 748329043124105685380236944607430902756348097485687700844202590866325507516971596503116014692⟩, ⟨47, 58, 5355929424268386386488426460945385589820058292907546070994958803720923791263439408540832⟩, ⟨52, 55, 1899548526745832051967376360717845422993214453980383485596399736799604061420909121780422⟩, ⟨52, 56, 1465560102244028540459795744120009527201674344841737930017476372415005230406511507130230368510⟩, ⟨53, 55, 1370674714083280229093524980934170595790959759106544287804755299301567465173391411274970⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 17
  halves := tab [⟨⟨13831, 7⟩, 2155750486406711085675960278911277919637837482228618536664957776644844515500857806359177012267, leaf106_low0, leaf106_high0⟩, ⟨⟨9246, 0⟩, 4857842594546190915917596707862077503304144314471574894803428946989195305341037428540335307091, leaf106_low1, leaf106_high1⟩, ⟨⟨11326, 8⟩, 507092697952129698112812312543017443025856161221654034591214338733051086080333348366724294277, leaf106_low2, leaf106_high2⟩, ⟨⟨13447, 9⟩, 483680406971693309932765192562058978535598664664701685556013483234241074637174038542027562225, leaf106_low3, leaf106_high3⟩, ⟨⟨9895, 12⟩, 59561987265864773638688113091905052984887040752700480681343939770468440133948425501225238502, leaf106_low4, leaf106_high4⟩, ⟨⟨7104, 0⟩, 861937320004838057545458488306681199761778631627296588549641001984217544713150618041332740764, leaf106_low5, leaf106_high5⟩, ⟨⟨11576, 2⟩, 95069220352666666881235053496031307913503327934193549056979550220220673967283545037833671972, leaf106_low6, leaf106_high6⟩, ⟨⟨11544, 2⟩, 1145823340076948440667505057305293725082807528556392817708655530320174018375299575336378668668, leaf106_low7, leaf106_high7⟩, ⟨⟨2424, 10⟩, 584948469509936602309921363722798164989273984075375003384588884636440972783379977756256927696, leaf106_low8, leaf106_high8⟩, ⟨⟨2544, 3⟩, 3402426875142382929181831701509530626344810592594329205487750494240407466630521871293476576977, leaf106_low9, leaf106_high9⟩, ⟨⟨3384, 6⟩, 923817520222570846135908629487521967141485249466240977424499745021326970659859655982057206846, leaf106_low10, leaf106_high10⟩, ⟨⟨4801, 8⟩, 1762262085563199421356989267534220838122663059885992017911811457628746741363638704874895666023, leaf106_low11, leaf106_high11⟩, ⟨⟨11324, 8⟩, 272147423700879723439187160291992194141361590857878270211505869747106919795136914257292477472, leaf106_low12, leaf106_high12⟩, ⟨⟨2392, 7⟩, 1516882695155446447384763792531462889267343351613685521089483202325606229609898871317144636856, leaf106_low13, leaf106_high13⟩, ⟨⟨4833, 8⟩, 247719977490654504401364424128179529691032581593974484223094620100646512507566368211412723057, leaf106_low14, leaf106_high14⟩, ⟨⟨4803, 2⟩, 2438486897106073307599610072735816019869042018776840751054605048998136278954853337095382090841, leaf106_low15, leaf106_high15⟩, ⟨⟨4835, 8⟩, 1110898622479030925113377194656326634844761609706575073276099621928181782717761873434738362390, leaf106_low16, leaf106_high16⟩] }

def tree106 : ProofTree 45 := .leaf leaf106_data

theorem checked106 : CheckTree geSystem105 graph tree106 := by decide +kernel

def normal107 : IVec := tab [0, 3501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta107 : ℤ := 5588

def geSystem107 : LinearSystem 46 := leSystem105.append normal107 beta107

def leSystem107 : LinearSystem 46 := leSystem105.append (fun i => -normal107 i) (-beta107)

def leaf108_low0 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf108_high0 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf108_low1 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf108_high1 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf108_low2 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf108_high2 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf108_low3 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf108_high3 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf108_low4 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf108_high4 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf108_low5 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf108_high5 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf108_low6 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf108_high6 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf108_low7 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf108_high7 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf108_low8 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf108_high8 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf108_low9 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf108_high9 : Dual 46 := { den := 3501, massCoeff := 3501, terms := 2, row := tab [27, 45], coeff := tab [3501, 1] }

def leaf108_low10 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf108_high10 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf108_data : Leaf 46 := {
  den := 233338874920306420791853719112899216592926067029800445667544286593657947768445862763484414235334334180983542698754700546368
  productCount := 83
  products := tab [⟨4, 15, 5153492486919128762013729036776648712649696475686524454443242186976323836825569367834681708168738531629061597836232454400⟩, ⟨4, 20, 14397493490346762209242847019410885617432101206010757149026717386428535920020370213802919878554153096341946910739876366400⟩, ⟨4, 36, 14397493490346762209242847019410885617432101206010757149026717386428535920020370213802919878554153096341946910739876366400⟩, ⟨4, 45, 5434907319926358619359716828381170679101323275989282389196742213232018539095288606088594192750416541508391824840229620000⟩, ⟨5, 15, 58393064965508424272066360318276174797151354516801766076788488243600599585875306345029273609130267813336742328947412000000⟩, ⟨5, 17, 16057716136063426297887461562620668868088898934994570821013113050936980366118381017100179085906893775972034225993899929600⟩, ⟨5, 18, 18705465193185395420875457055378072322892611908153040971163463847555378914411410569444485336775534341421688122327811872000⟩, ⟨5, 58, 139253995681844706565448216180075710084151515891836909915039367968234683717490813735133263599826152718289365359118000⟩, ⟨10, 22, 14307277389207850040707630625140175804813739906023068169851253005773177008900417869019547105701951237475082752570860880000⟩, ⟨10, 47, 1583030445062222953807172156253945688530643233711939330005744905165725888366063257494823455509393149132249812391274480000⟩, ⟨10, 57, 704006453404581486729419125126122280607816779314724476436650489707966962985593534355993248085713933710583566607602000⟩, ⟨11, 22, 4603039360892612479643859310794856947439178398237963799934762347918913425321776045541093634972836346535989515180819664000⟩, ⟨12, 22, 54558715595223757490407344943506198447327312865122529368538815623240099448207288210552767489496651759881864141777903472000⟩, ⟨12, 58, 31877208859998036995348183830110765452344280089886403746965451278587055755026621881539975619505658444224573156070825⟩, ⟨14, 14, 4603039360892612479643859310794856947439178398237963799934762347918913425321776045541093634972836346535989515180819664000⟩, ⟨14, 23, 4603039360892612479643859310794856947439178398237963799934762347918913425321776045541093634972836346535989515180819664000⟩, ⟨14, 27, 14397493490346762209242847019410885617432101206010757149026717386428535920020370213802919878554153096341946910739876366400⟩, ⟨14, 38, 3482666979136890498375778743758680514767415114166266526012638791364596954405339166488611602120664928090949587260803856000⟩, ⟨14, 41, 4603039360892612479643859310794856947439178398237963799934762347918913425321776045541093634972836346535989515180819664000⟩, ⟨14, 50, 10823349765994319993588027255501056224611421050574017934866017962794750152981395117682206316003921836550045238444899296000⟩, ⟨15, 15, 46223987242902468976065209158445244550201428813221049374573454639744056249040753596421746700095988546373538499697674000000⟩, ⟨15, 17, 39733799892189498607512640959677500230251276945262546642354546744884233032397475565581254906331592852376543371185865696000⟩, ⟨15, 21, 22730806545738392656396981343458743797179769025462928439164002290357796821695285255630441132727918407400770367747950416000⟩, ⟨15, 22, 65952616531561937058686929841555262843162533807806972172396769669741723361958712730676998962521214541629324384155401824000⟩, ⟨15, 27, 41567820096794053807709706473035867880599701654562339838171810005314268738733187386846856742077936334834043501841899916000⟩, ⟨15, 45, 16279443321081743957523989011523134499261638091800455156477683652657767158964492382888626326191945361541415512544687792000⟩, ⟨15, 48, 18356447436176893337883832289342273696595573763623710403370701284590402101585781627906691107092884431874233528013072064000⟩, ⟨15, 55, 26753171409011750551778219791122758014887473006787541662899803542785144927816153840480557792978164938815996365942000⟩, ⟨16, 59, 14045175089820873096086056679738805633990926615025294574062733999130355929409246419090676168841666995412332900316548000⟩, ⟨17, 17, 61702724550689735469491424094098654893852713737474627377150019602663985070948174170247999782144759805657551405707290488000⟩, ⟨17, 19, 4603039360892612479643859310794856947439178398237963799934762347918913425321776045541093634972836346535989515180819664000⟩, ⟨17, 27, 8962678066838381772641242515394855947275612671291464715288155194200545539615329801970029593272121795073794765626148201600⟩, ⟨17, 57, 23405755637699086132325466532727342694136271801038909896212580808666483922135290604684217862001950341692146045869600⟩, ⟨17, 58, 125091362561541308548102917426106303477371987379755924021976567179546138920895109989358968465732571740789289093286400⟩, ⟨19, 48, 45743623906168306288567406747230352187034187034187813598102639808161131878357652854096951993794793005994591311486954409600⟩, ⟨19, 52, 12099043060853345509172149857946823417969760655881325931110574764074044234193363474690065491811791490923373010557903766400⟩, ⟨20, 20, 3489176637041819265662462442345145338159503740547885715780886714339110219740676249042795922872292339171493418265029657600⟩, ⟨20, 45, 7193485552282748775065192318515039521831732181861729703055007291604716638001008837140253636750198078831402615690908928000⟩, ⟨20, 57, 96707501975919479911081191177857935317632812945377821509157407527280898686031859630206884654628213427301657693399200⟩, ⟨21, 27, 24280820770257197023015314862833672683602165728318403459193215298795837247154810005695835311351149862860938849789163200000⟩, ⟨22, 22, 19782544505597801901397043507703802188581813534094594638566173972194610483603770280738681429410641128818969003837926704000⟩, ⟨22, 39, 34774767153825881280354273596398151190673146445475388560781937261017585088697127295787925088239128194052700796791931200000⟩, ⟨22, 40, 5434907319926358619359716828381170679101323275989282389196742213232018539095288606088594192750416541508391824840229620000⟩, ⟨22, 46, 30315656263274271227987585836419065425790373296935493263834426644516235693662224004355591544444055732319250147376524904000⟩, ⟨22, 52, 14286042098092142656602684234601934356494906896886113708745722389067020159907615764575733306658237766250629939580032144000⟩, ⟨22, 56, 49172157989462876709397284435765558524602234079203556303793631730955376108861771713236457267114676150938577484008234548000⟩, ⟨23, 58, 8245077512664306613598519889374444006870558932064581317729886867712337735071295985525873966752663361173519300787200⟩, ⟨25, 25, 7429415760918201546653046872004071994356431534819311492401961761295466852027427537945634891788069404382697881314615773000⟩, ⟨25, 45, 10038705342800669673702270943447109521580366546290382105935696495150627317682546369721108154276460186218088684370858544000⟩, ⟨26, 26, 5018036292519820718089831738318959021277780917185803381566597828417806364411994067843805964345904304991260695623093728000⟩, ⟨26, 42, 9866893075748973194826920578031735995552482363449342534840378930048955257109526621400306470465289550557101744936608867456⟩, ⟨26, 58, 8245077512664306613598519889374444006870558932064581317729886867712337735071295985525873966752663361173519300787200⟩, ⟨27, 41, 14397493490346762209242847019410885617432101206010757149026717386428535920020370213802919878554153096341946910739876366400⟩, ⟨27, 46, 12847517025714808847430886169312156244208961410741331425573410065167910491028029454948315716751679102287892897052876129500⟩, ⟨27, 48, 24892812578248916676429461645852723981090802211492290805001975326639409050183852038059224953519795762960418763255293078500⟩, ⟨27, 51, 5434907319926358619359716828381170679101323275989282389196742213232018539095288606088594192750416541508391824840229620000⟩, ⟨27, 52, 5434907319926358619359716828381170679101323275989282389196742213232018539095288606088594192750416541508391824840229620000⟩, ⟨27, 55, 25186308632746309420101909193686755745796569637477819839592749638173039479235381943850919721028946071531980937115500⟩, ⟨28, 28, 49172157989462876709397284435765558524602234079203556303793631730955376108861771713236457267114676150938577484008234548000⟩, ⟨34, 57, 23405755637699086132325466532727342694136271801038909896212580808666483922135290604684217862001950341692146045869600⟩, ⟨38, 47, 1105870557356263807541124056075031253504345083645212593567994308158426521067098218742829276502770380009922380788975632000⟩, ⟨39, 44, 10960284460917828441118334587898146589119701953853293665300591301377334790996283705661316611865528933151492767819538464000⟩, ⟨40, 44, 98150400340596017140733256500691067523326119606384225665641907524886379246772693493659204755003818727388587177485035656000⟩, ⟨41, 44, 38186953894732912783897469538743523997766004479728711576891594618968637890623201844600529424457612128194036588830561156000⟩, ⟨41, 46, 29196532482754212136033180159138087398575677258400883038394244121800299792937653172514636804565133906668371164473706000000⟩, ⟨41, 47, 46483643881300469432956399919161718034380864058309912389600644380994531736609329663961409687476409405111352775135817936000⟩, ⟨41, 52, 34667462158036932846689180409300694038427640736443635933222952997469302254709147588703779490823990312768195320047544669440⟩, ⟨41, 57, 149011798314543871339339150285997057524780612397918525736757113843994695777569396706840517444422354659841302465940000⟩, ⟨42, 42, 8965490524653714063563935977360566825680322427368366607915246069579639884647111747098084063699911938240199847488378784000⟩, ⟨42, 59, 15583435250916139191912810552657158223870356488273741645023356056946545320489368988159501732532221792577337053257960000⟩, ⟨44, 46, 9427825761703905591562714175023498767249164147439994232034214101875878624046776733524726357255941421498732216019145792000⟩, ⟨44, 54, 2283157412937100424571205242972911883458090143337963378110046957156829705921308455525802126634878181820876930983110160000⟩, ⟨44, 56, 4569295449128687925414696654670331484779702597568012870290733662299503837046169533056207128108705290772068322711629080000⟩, ⟨44, 58, 77288792837731438277471595629670268927652012895229312480514986514218003512302939077995745923384474712538951223404800⟩, ⟨46, 52, 36183732868726420963244174383464939105714734367063437107240656707100166369229229590595396088832196648515512013966125152000⟩, ⟨46, 57, 173886474499780300145022718521734278678973887898998016895984745305608306375093438693916726132200219979049239027072000⟩, ⟨47, 47, 9333547504086866535647087033273263779576672505965594289713871960857119837806308966189479093683382007283744893858954334080⟩, ⟨47, 57, 974024986629968890028030948674512715576051541616475050813552382441391856875018783179938385768201116872263701655104000⟩, ⟨50, 57, 137582219519091402354888047002411620137575217755210796522539901527645281836207442980939488507825084445788958835936000⟩, ⟨52, 52, 9687346236191242342955009104931636594325968756191726925244542197640512467037234035304964763299539086982226198499817224000⟩, ⟨52, 55, 34211821493423064079893584703812961098215752875498813695617137499197656287962046424860969861911308249926608304201600⟩, ⟨52, 56, 15359002221915096830811662206652206219556549693361104527377257657106652897655951463349775723782780518315023243059038777600⟩, ⟨57, 58, 1146655403532756775912011617861680517585168428044474058692095424350157922810367580755338894114833189245242464000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13831, 7⟩, 29563272637379215271280366168738844550695342779076542999093712093212596771332200345396540115739219027595572061996687936000, leaf108_low0, leaf108_high0⟩, ⟨⟨12935, 10⟩, 22301396691181008536501889371537886906953111297439915559493322384348870408917729388240348276942594176695673640193961683200, leaf108_low1, leaf108_high1⟩, ⟨⟨11576, 2⟩, 7313600656187470046589135361893229081011571739749159704626541461865653604251212249626084364453396348990994133247688097600, leaf108_low2, leaf108_high2⟩, ⟨⟨11544, 2⟩, 19600449758582419724858882769873853937111012262527748008399131117799951659393248828997906096735102215295864277103804101568, leaf108_low3, leaf108_high3⟩, ⟨⟨3384, 6⟩, 13220322243749102741709755004636350962573190518364864433022481530959093254683157175905777753092609075472726478553759680000, leaf108_low4, leaf108_high4⟩, ⟨⟨7104, 0⟩, 11284081611158560578502523183577348265464025482169112267357012733333305503392774225099542945731204499306772755960739264000, leaf108_low5, leaf108_high5⟩, ⟨⟨9246, 0⟩, 46725781970086614186541698145428963573129486115064075890669570450808342471604967150388872328452254451886906962415785068000, leaf108_low6, leaf108_high6⟩, ⟨⟨9278, 0⟩, 2446539319550947977889144700726936770531237878365817638194986097210254216987236950508382462302328180153013078337864832000, leaf108_low7, leaf108_high7⟩, ⟨⟨2544, 3⟩, 41924736973892912297144356456173008810258193198302805566319116339603215242414908695678694658559656021828073706535230448000, leaf108_low8, leaf108_high8⟩, ⟨⟨4803, 8⟩, 24586382590288465526306939004149253494908729762235412393381471865080882276527553439763538368052646440657976112053905552000, leaf108_low9, leaf108_high9⟩, ⟨⟨4801, 8⟩, 14372310468249703904529028946163540240290165996504991206986940519435782358940874313878726865273323743099969492355273884000, leaf108_low10, leaf108_high10⟩] }

def tree108 : ProofTree 46 := .leaf leaf108_data

theorem checked108 : CheckTree geSystem107 graph tree108 := by decide +kernel

def leaf109_low0 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf109_high0 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf109_low1 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf109_high1 : Dual 46 := { den := 3501, massCoeff := 3501, terms := 2, row := tab [14, 45], coeff := tab [3501, 1] }

def leaf109_low2 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf109_high2 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf109_low3 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf109_high3 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf109_low4 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf109_high4 : Dual 46 := { den := 3501, massCoeff := 3501, terms := 2, row := tab [8, 45], coeff := tab [3501, 1] }

def leaf109_low5 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf109_high5 : Dual 46 := { den := 3501, massCoeff := 3501, terms := 4, row := tab [8, 30, 39, 45], coeff := tab [3501, 3501, 3501, 2] }

def leaf109_low6 : Dual 46 := { den := 3501, massCoeff := 0, terms := 2, row := tab [8, 45], coeff := tab [3501, 1] }

def leaf109_high6 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf109_low7 : Dual 46 := { den := 3501, massCoeff := 0, terms := 2, row := tab [14, 45], coeff := tab [3501, 1] }

def leaf109_high7 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf109_low8 : Dual 46 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf109_high8 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf109_low9 : Dual 46 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf109_high9 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf109_low10 : Dual 46 := { den := 3501, massCoeff := 0, terms := 2, row := tab [8, 45], coeff := tab [3501, 1] }

def leaf109_high10 : Dual 46 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf109_data : Leaf 46 := {
  den := 503691382230692132653292277423334005033203074585
  productCount := 77
  products := tab [⟨1, 44, 7012074098087856493511245319193849790143402600⟩, ⟨1, 48, 1964108384962891602662945079515999195498994780⟩, ⟨1, 59, 9020157880971894263064348249431288071433550⟩, ⟨4, 16, 20415163365521114818790760045001636439722116900⟩, ⟨4, 26, 20415163365521114818790760045001636439722116900⟩, ⟨4, 32, 20415163365521114818790760045001636439722116900⟩, ⟨4, 36, 36728801541956567909320355490481751901434772120⟩, ⟨5, 15, 36656412073736153395397524022751500388278289480⟩, ⟨5, 23, 8017949486505551469798034285296854140836554340⟩, ⟨5, 26, 3008662729629775960461666097266424022542388880⟩, ⟨5, 44, 43369029552278708446596107890138580991127306110⟩, ⟨5, 47, 34468136806006092694350133152206209248226680180⟩, ⟨5, 57, 386077078463767436600854397925594514650990⟩, ⟨10, 57, 1081192237969781533464602680518088874925408⟩, ⟨11, 22, 33915283649194475743152113285162982629331419100⟩, ⟨12, 22, 241267530010452330446149115559052344246723194770⟩, ⟨12, 28, 57766254557580299794237074696152902528085092440⟩, ⟨12, 30, 3561420748195557895455159366427600775298902670⟩, ⟨12, 50, 3054777066673662284883262072976930569486615050⟩, ⟨12, 52, 6982285797393638923778164589672412236666304510⟩, ⟨12, 58, 263914044591833191238418975174200884850202⟩, ⟨12, 59, 25672348981403287429853922600003782909330720⟩, ⟨13, 22, 55179856522514791125448170455967389145657894240⟩, ⟨14, 26, 28033973267478192446235092295750518137162479330⟩, ⟨14, 44, 44615704190242401589558039757716517396311316316⟩, ⟨14, 48, 55179856522514791125448170455967389145657894240⟩, ⟨14, 53, 1964108384962891602662945079515999195498994780⟩, ⟨15, 15, 58282693980094294124206094449448915204958541830⟩, ⟨15, 18, 1964108384962891602662945079515999195498994780⟩, ⟨15, 21, 98024744637480944794751294397489690659088751200⟩, ⟨15, 27, 221540078197157461409755388332419941947365113760⟩, ⟨15, 57, 714771608656137439847891514715941078103350⟩, ⟨16, 44, 37780501227245685007561781857773332059180573770⟩, ⟨16, 53, 34764693156993676306657410410965752705935777340⟩, ⟨17, 17, 105593101540476989993136967876235542918041485250⟩, ⟨17, 38, 2872450605855186995268071396763197645256833490⟩, ⟨17, 41, 1964108384962891602662945079515999195498994780⟩, ⟨17, 46, 79201942072315378613889224798652666049943587170⟩, ⟨17, 52, 54883300171527207513140893197207845687948797080⟩, ⟨19, 20, 13408847372674555538075264495076926458148796120⟩, ⟨19, 22, 40831034770248036204012507732339789603262533900⟩, ⟨19, 38, 38898558543985048592104834564127265042252264630⟩, ⟨20, 25, 55179856522514791125448170455967389145657894240⟩, ⟨21, 52, 34282079670924701053022844077767380245030505990⟩, ⟨22, 22, 137764077067669425222127515375582620311886608570⟩, ⟨22, 27, 61245490096563344456372280135004909319166350700⟩, ⟨22, 41, 76710426804405403549827566097018771428092947780⟩, ⟨22, 46, 147294163204051739240338230396546044138069058330⟩, ⟨22, 52, 10200867726712236369591388736558415612611694600⟩, ⟨22, 59, 27438056627397330246240602490138158087286420⟩, ⟨25, 26, 4011887717677604957794037953065241232876786400⟩, ⟨25, 34, 15372955757637447140738209574592925653647790900⟩, ⟨25, 37, 24022085549800587488441054342685276904285692930⟩, ⟨25, 41, 12661017509840745305496882721157592483514688430⟩, ⟨25, 43, 7939396448397581596688940469760722900056475860⟩, ⟨25, 50, 3927508730719976638894902516695481667179689460⟩, ⟨25, 53, 1964108384962891602662945079515999195498994780⟩, ⟨27, 27, 40830326731042229637581520090003272879444233800⟩, ⟨27, 38, 57143964907477682728111115535483388341156889020⟩, ⟨27, 39, 20415163365521114818790760045001636439722116900⟩, ⟨27, 46, 1964108384962891602662945079515999195498994780⟩, ⟨27, 59, 56287712697573126469735195431215810214252180⟩, ⟨28, 28, 133853683672677279711507693990165643045431536700⟩, ⟨28, 30, 1964108384962891602662945079515999195498994780⟩, ⟨28, 59, 10809340308232007697365896442215075984098660⟩, ⟨29, 44, 5084540489926506021006338732634935501123189244⟩, ⟨32, 44, 1552103111625906875988889448920454581043699220⟩, ⟨33, 44, 53043927068496250257635000084133348581898021126⟩, ⟨34, 52, 4549798380822593705020861677364995854107892880⟩, ⟨37, 53, 62278960007930141916812968321835185641857148000⟩, ⟨39, 44, 120549978488385540343158381260125701373519194510⟩, ⟨41, 46, 84624669163415607014109010415119055826114271860⟩, ⟨41, 47, 48044368145832495318069392180753396632941103260⟩, ⟨43, 46, 9809527151642066502242911148444462883166929330⟩, ⟨43, 52, 3054777066673662284883262072976930569486615050⟩, ⟨46, 57, 1144181338573915727976796981647586151681742⟩, ⟨52, 58, 15682680073519997015464298380500611041008⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13831, 7⟩, 59504775438199264582515086661181823132885995305, leaf109_low0, leaf109_high0⟩, ⟨⟨7136, 0⟩, 14016986633739096223117546147875259068581239665, leaf109_low1, leaf109_high1⟩, ⟨⟨3352, 6⟩, 27589928261257395562724085227983694572828947120, leaf109_low2, leaf109_high2⟩, ⟨⟨2544, 3⟩, 83729343754698918215028012831557900421328293420, leaf109_low3, leaf109_high3⟩, ⟨⟨11576, 2⟩, 46208004892599530605885705441118163988361627040, leaf109_low4, leaf109_high4⟩, ⟨⟨11544, 2⟩, 7535626326987667021928429316467626334667850455, leaf109_low5, leaf109_high5⟩, ⟨⟨4803, 2⟩, 43297700111813216244021197615171977837643600315, leaf109_low6, leaf109_high6⟩, ⟨⟨9246, 0⟩, 115913987655598596038600164807826152133016329760, leaf109_low7, leaf109_high7⟩, ⟨⟨2424, 13⟩, 18648943870588354876963607762287479799137651210, leaf109_low8, leaf109_high8⟩, ⟨⟨4801, 8⟩, 55030780029072883808487737949508066501244905550, leaf109_low9, leaf109_high9⟩, ⟨⟨4803, 8⟩, 32215305256137209474020703662355861243506634745, leaf109_low10, leaf109_high10⟩] }

def tree109 : ProofTree 46 := .leaf leaf109_data

theorem checked109 : CheckTree leSystem107 graph tree109 := by decide +kernel

def tree107 : ProofTree 45 := .split normal107 beta107 tree108 tree109

theorem checked107 : CheckTree leSystem105 graph tree107 := ⟨checked108, checked109⟩

def tree105 : ProofTree 44 := .split normal105 beta105 tree106 tree107

theorem checked105 : CheckTree leSystem97 graph tree105 := ⟨checked106, checked107⟩

def tree97 : ProofTree 43 := .split normal97 beta97 tree98 tree105

theorem checked97 : CheckTree geSystem96 graph tree97 := ⟨checked98, checked105⟩

def leaf110_low0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf110_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf110_low1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf110_high1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf110_low2 : Dual 43 := { den := 1647245, massCoeff := 0, terms := 9, row := tab [8, 23, 32, 34, 37, 38, 40, 41, 42], coeff := tab [329449, 329449, 329449, 329449, 329449, 329449, 329449, 2, 329449] }

def leaf110_high2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf110_low3 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf110_high3 : Dual 43 := { den := 988347, massCoeff := 988347, terms := 4, row := tab [30, 34, 41, 42], coeff := tab [988347, 988347, 1, 988347] }

def leaf110_low4 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf110_high4 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf110_low5 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf110_high5 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_low6 : Dual 43 := { den := 5, massCoeff := 1, terms := 9, row := tab [0, 8, 27, 28, 30, 31, 33, 37, 38], coeff := tab [1, 6, 1, 1, 3, 1, 1, 1, 1] }

def leaf110_high6 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf110_low7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_high7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf110_low8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf110_high8 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf110_low9 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf110_high9 : Dual 43 := { den := 5, massCoeff := 6, terms := 9, row := tab [0, 8, 27, 28, 30, 31, 33, 37, 38], coeff := tab [1, 6, 1, 1, 3, 1, 1, 1, 1] }

def leaf110_low10 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [42], coeff := tab [1] }

def leaf110_high10 : Dual 43 := { den := 1976694, massCoeff := 1976694, terms := 5, row := tab [7, 30, 33, 34, 41], coeff := tab [988347, 988347, 988347, 988347, 1] }

def leaf110_low11 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf110_high11 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf110_data : Leaf 43 := {
  den := 2539573580976023115516943280339358343115606681219900788019523303697236625155723828551887137552266888956068126845350005667777103651280
  productCount := 87
  products := tab [⟨4, 20, 16571292265759776223748480277746925076630348154500580529216162445363289836009580206907803245126942819147672475848243449529182592000⟩, ⟨4, 55, 16766674321629727437578583511405331403475042828582047124356286249023156680811071624548668883627858251350661737070323934336000⟩, ⟨5, 15, 68934596626701566403079658050073731487339871191021008851856050346143435596321068586010337875019109311465277060905084382202693600000⟩, ⟨5, 22, 194307247701584493541719836139293237586698997777793951143064424331552916720363222719698748104226461641420595547546196212695606736000⟩, ⟨5, 27, 149141630391837986013736322499722325689673133390505224762945462008269608524086221862170229206142485372329052282634191045762643328000⟩, ⟨5, 47, 90194913730617028414275857138813452359373171309290618107964551200956241238391766187209619438515568906881449302508086433397459968000⟩, ⟨5, 52, 166300717471935762485530451463992334056879728546393274724302989015132824056871039566185266945639551674829848202373368096502956544000⟩, ⟨5, 55, 185823671705493556519846932096167441620683189752932077138205549032970483986769588696759156324346905320611417518640366945568000⟩, ⟨5, 56, 547195972648506864891097953038806267689228913438736710928136457985221229432984853600200072073549477869286472210088337220848298656000⟩, ⟨7, 52, 4043870286190582334855819430835535458588536392798111410991046010751471604089917462911816635853031826487867526948635841783992408000⟩, ⟨10, 52, 219149031347059172623963087530965363227874185428998159511372625435445232717075933167749007128766333906520171155856021557796461664000⟩, ⟨11, 16, 209320529335130458215373227847758431786139221961273393569650459203794961674007073134771172869658025597985327116138842409143771868160⟩, ⟨11, 27, 209320529335130458215373227847758431786139221961273393569650459203794961674007073134771172869658025597985327116138842409143771868160⟩, ⟨11, 41, 418637698142882687390510529462087507060080490236090948560544662781157804882793333158298851467981770788418670136992619655777764264000⟩, ⟨12, 22, 715145784054867300640606948718121538982781741193788927761614870670120474675190418990916867589417155649969518085411784755863454912000⟩, ⟨12, 27, 295296574386940198405750535181943752092279169148513251872369406366502810159124205431234982246012091515625675223691082400040375840000⟩, ⟨12, 47, 1000342142624110961055326925840954827911700562395426268814593156059166517394577189820890153175147507308125171124589632861716912016000⟩, ⟨12, 55, 672304578152875155111293936874441913059233594566503608214891983295284263718292691870007512431418484668181686444587747076704000⟩, ⟨12, 56, 73373851870141802107881513396733375319237263859052730962829508997647889265862643660923234753904770090880986395870593187040529984000⟩, ⟨13, 55, 131394520216521599819774211977873882603653141030237434637888680732756754840958355330447452032634792574860228413944569809278000⟩, ⟨13, 56, 55448701740779163892782851584382451266235826521336549478217836129954676143416335517655477015626724607737572203575181411361293280000⟩, ⟨14, 14, 211841904318992878012085157801880854516049116520812823303012343984331362705108399835995507866536111481259906507206728258441025401600⟩, ⟨14, 19, 47865874047223395511214851147816641700402948046272095696170454560769251322128195812309084033175572530490947146206680162854712230400⟩, ⟨14, 22, 764864631059716364295839673607089742131930966074042789003274930899693696077511081705549192203351791370591069801836075240104579784000⟩, ⟨14, 23, 47865874047223395511214851147816641700402948046272095696170454560769251322128195812309084033175572530490947146206680162854712230400⟩, ⟨14, 41, 50399018428994865174432395640755118879696599100540078709859739917899266827599147740634151324898204814353753610394023765740077376000⟩, ⟨14, 51, 165174018844077119108257209922908375154055340141607412429422887463539783243477604338772087630289690213618263864958914383112015104000⟩, ⟨14, 56, 474985010618568208615243368811254052249600159854611751364525327817575614725664609288753739774244316384751351773197473241977803264000⟩, ⟨15, 21, 512006157203162440784164234388047634676129204572018944778705019103210517614610517481576783733004836095641291718496634806521619400000⟩, ⟨15, 38, 47865874047223395511214851147816641700402948046272095696170454560769251322128195812309084033175572530490947146206680162854712230400⟩, ⟨15, 43, 231848563074926720531733647367904032959076086520425054230153304616417705301155267873610820455573824718637738211721788262282231392000⟩, ⟨15, 44, 447557638510086132483588795111538781542263435003193916589470961424905193715137247003388453732540622548115175586026858131543170432000⟩, ⟨15, 55, 48430231535304296478073845671425766153388382871878091091661587034482070894258995891431940435065389514503455918019359762163200⟩, ⟨16, 16, 224642011065447926554191237767321180124568791891619789881763651962953378343273343764948122416275865088262379900482148121368363584000⟩, ⟨16, 22, 1250513801359490511148366210364422713061026325173610611079583488430935821037915479989542587593030434689041657551714908105281834304000⟩, ⟨16, 27, 208072418170965845683379683823579694226366456580696102264690543897741685981870290969823976985950536752816914852995775287759542136000⟩, ⟨16, 44, 863942437133795570720356170319957646966403757712508326496366570912355567230443124969129952391257911082118714381425134250345645632000⟩, ⟨16, 52, 295296574386940198405750535181943752092279169148513251872369406366502810159124205431234982246012091515625675223691082400040375840000⟩, ⟨16, 56, 886062159116666983654276861332798814672219860245042537078055588095926826278925389552350923370004748760900748693101679948967866425600⟩, ⟨17, 17, 679968413743655492364484146544694740394736323515644567846938192233873186824989257654231321544589381143820896528398726130033800344000⟩, ⟨17, 20, 46835973068748301960256334883365668876931163303473208391232360763867453906385683402413089397215852219896367340806741347875256332000⟩, ⟨17, 23, 26536578262567248759555429493884182528668765461621880523535808722590639157455257750351315018972873427736476561376628094465488320000⟩, ⟨17, 42, 211052565290720474228415164518321106740612605088978272387254755558402417179123376252351323823239704644546633817913272243952562896000⟩, ⟨17, 44, 90054983678286727173384914984564406666439746619759360500084287047940573310938587471936909479280283228169532160416429384409476320000⟩, ⟨17, 45, 235854585763046404687789520324584880180831180887948597283806061499638745565538080277474506338175532273171435632226700370485812064000⟩, ⟨17, 55, 920177733208475100266142849792451764388298687231446630238409728320382703873124849996954316424058390407227131770188158994784000⟩, ⟨19, 48, 552219974133494157487420466963942209316316852514446266066532475811941843685591385208775626955367924263986451505553557998617171590375⟩, ⟨20, 45, 201876713411532619509184755273001638815159514945538898227032264674980146945189289749878846157584763946281423591864387437999952792000⟩, ⟨21, 21, 27306995050835330175155425834029207182726890910507677054864267685504560939445894265684095132426924591767535558319820523014486368000⟩, ⟨21, 27, 448433645490948219512078414951018671857606098874229231932575845727570252602238802671596618020431001428004045832259506172552020560000⟩, ⟨21, 45, 190531541007318660389650756410302453816580536887396320170065275762477352741930294110718727496450556067327645329325037544445373024000⟩, ⟨22, 22, 794423502171224759403367850033065088962100780181077189396128156819832688253725939329363444544912529277421688319735086292621441875200⟩, ⟨22, 25, 454763095571516534243850554504577023179005115292791281955765441778661717133943598353431564891485287861604330042439470587160345792000⟩, ⟨22, 27, 116414031532508512851978394345071883252677798092164307444421351711887865057637759764232195038241099575430020011784498019167020832000⟩, ⟨22, 33, 209320529335130458215373227847758431786139221961273393569650459203794961674007073134771172869658025597985327116138842409143771868160⟩, ⟨22, 40, 324309234733504662801124995590138843698461901112229177957461107053798760817394492967939222520234082793267991821363718096192643456000⟩, ⟨22, 41, 86517753858458230474791038564329011134050530119263802452385585592750923537603123915924958726186308175519987410227727949671148192000⟩, ⟨25, 44, 158562067938687325065404013453184701526287263836845182173562303599818024548685827125815198926056039472438680794835936692549374016000⟩, ⟨25, 45, 216755178708014696961268328246584779505797535462645713369753045226807829740791977319997627106530674787248188826247987127319140928000⟩, ⟨25, 55, 82970505422070820740550326478235868014774581262730937535664205615751322263065080975566773163785082608096513782636597955584000⟩, ⟨25, 56, 482555497081911293626659650728883284417463608457183974235234256973795574475811986588755652146945363075776063151371514363222179392000⟩, ⟨26, 42, 178736694878194888419199150913645719741485104141504795268202479396029853421827671557204986321339870055205687290820643423367547136000⟩, ⟨26, 52, 216755178708014696961268328246584779505797535462645713369753045226807829740791977319997627106530674787248188826247987127319140928000⟩, ⟨27, 39, 16571292265759776223748480277746925076630348154500580529216162445363289836009580206907803245126942819147672475848243449529182592000⟩, ⟨27, 44, 568644962588497033881929459659860266338543684927723174121399750173056876866796506261836555495075570367604612101330565006220775328000⟩, ⟨28, 41, 2539550539727685706289454602564716267993600854677213966102376894751924167368468166708620847315703987034380806923743308640347232224⟩, ⟨33, 41, 209320529335130458215373227847758431786139221961273393569650459203794961674007073134771172869658025597985327116138842409143771868160⟩, ⟨33, 47, 506865025418900233559829416561270530854689882517880153728252178582174165092060518869827617674121989181759132246096915510521978448000⟩, ⟨33, 56, 190531541007318660389650756410302453816580536887396320170065275762477352741930294110718727496450556067327645329325037544445373024000⟩, ⟨34, 44, 186641666172757624197176784043912882346517653175072351725596374192611294228285009842440809260551738806141240026925713044652025500800⟩, ⟨34, 55, 82970505422070820740550326478235868014774581262730937535664205615751322263065080975566773163785082608096513782636597955584000⟩, ⟨40, 40, 204153880172993004403293549049051490484260239231054959516147229054356875817684408042349544363990819907757774978035393873645453504000⟩, ⟨40, 44, 713126313176057198331786241932314265153758623838652002602485633071752442958014293277774338943197685248038246792727918991935889452800⟩, ⟨40, 52, 28776776654138081657670873683452875558001142829203557689545347249313588298792840415961709318024974357330094129447516245216399232000⟩, ⟨41, 52, 374495932125741670973560125723829127077397361058390999609567099686919692883829407072239018958997822972811916228386110029912955904000⟩, ⟨41, 56, 445907703463891302943800557306513725985498477827938907091554471486541868852323005860209346100583475984297633322730848507084380240000⟩, ⟨42, 42, 298151651763609509716303371848067517651182420783927054031356403389383362191049439461647475168280164223649680370881465793410931960000⟩, ⟨42, 51, 30566305392910961359552111565473014258699308180668573313168026817475516558095905717656419426066647787775897375210551357757439104000⟩, ⟨43, 47, 102287452294587340947769699269967738571964478868943340301345736038619167852341078936875006350215855033329226945539661042458430186800⟩, ⟨44, 45, 54968626401032158144793389665902949523671014170502466798752746639652038254728748197156295396443809243168415734280158195678511520000⟩, ⟨44, 48, 306543041215828867772712522265876261277063162479247471454605327566309264739586167885744035680147411546293624977267662645452943744000⟩, ⟨44, 49, 104644796109382024078258933372013434158530286474136454884620555462139588806137884256335130391903380370260917672234648898747976403200⟩, ⟨44, 54, 30938686778408353782206553533783345396876355589976210754546723590886385795351896447211624535825835375038141810238497161100676940800⟩, ⟨48, 51, 201876713411532619509184755273001638815159514945538898227032264674980146945189289749878846157584763946281423591864387437999952792000⟩, ⟨55, 55, 132943713307696183445464206374758948632062566113154018414472529114528353747174176003415249940187801020148013211902874000⟩, ⟨55, 56, 187486917735855382198976068553223551785329628136713064629501977185921919188268062576778820444227423323192372707616813061192000⟩, ⟨56, 56, 189363829826477075137007340129953307010758797131191644050534742918172077852807125811776631107299684426465576001464005649382377888000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 7⟩, 332253569599261111674786656927838132425126278147424545260858640388436326156726565421310435399316241711394649181706781759234069936000, leaf110_low0, leaf110_high0⟩, ⟨⟨12935, 10⟩, 147568477308500655906008848527409188545574103717730000732975954695044242157897474551987427614290907354700506348271570637209366196800, leaf110_low1, leaf110_high1⟩, ⟨⟨13955, 2⟩, 140597953756550073704606483186973911030787590570364787050650623930902376048081282585944406771803680943079906265674370028531334656000, leaf110_low2, leaf110_high2⟩, ⟨⟨12935, 6⟩, 129863379872438473617074383085695718249672770977812077812053363936177940376796667615781747874098499336985382172236873737290483466000, leaf110_low3, leaf110_high3⟩, ⟨⟨7136, 0⟩, 211183676461565442944070435371171142285783650020526214023250289142528430760114721231558996776779594711280088154711285665881506679680, leaf110_low4, leaf110_high4⟩, ⟨⟨4801, 8⟩, 235664662273898812079492324614731288027107004519907667214486498543461106944165328489581158961429594364686307567715791799034992464000, leaf110_low5, leaf110_high5⟩, ⟨⟨4833, 1⟩, 160854448773538633987623804001220032329729036860552899964258037479488478931208156432599784954737488622139283356014451411000880352000, leaf110_low6, leaf110_high6⟩, ⟨⟨9246, 0⟩, 395322313158107986657760679104096554793524416979641028347194410764620823064830038404206234015520545926896140554754562366181076000000, leaf110_low7, leaf110_high7⟩, ⟨⟨9278, 0⟩, 59404690987782121784548645674028450713300604787771086926371389350922202745461243665698733270542783322441656302309784997435022976000, leaf110_low8, leaf110_high8⟩, ⟨⟨11548, 1⟩, 301420050417883569505023943278486105478094507990337810437799167589928243603078759213710796338971687410629099866801729674911608736000, leaf110_low9, leaf110_high9⟩, ⟨⟨11548, 6⟩, 80620652054847165279030304843324325968050820783403617971504028404822989440268830689162566581450920223313676410277565353661816896000, leaf110_low10, leaf110_high10⟩, ⟨⟨2544, 3⟩, 344819706311649068376916771724383493268855895864429052278120899470903464927094760250344848993324945028521430664875238237404945292800, leaf110_low11, leaf110_high11⟩] }

def tree110 : ProofTree 43 := .leaf leaf110_data

theorem checked110 : CheckTree leSystem96 graph tree110 := by decide +kernel

def tree96 : ProofTree 42 := .split normal96 beta96 tree97 tree110

theorem checked96 : CheckTree geSystem95 graph tree96 := ⟨checked97, checked110⟩

def normal111 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 942559, 0, 0, 0, 0]

def beta111 : ℤ := 3146440

def geSystem111 : LinearSystem 43 := leSystem95.append normal111 beta111

def leSystem111 : LinearSystem 43 := leSystem95.append (fun i => -normal111 i) (-beta111)

def normal112 : IVec := tab [0, 442077, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta112 : ℤ := 1827920

def geSystem112 : LinearSystem 44 := geSystem111.append normal112 beta112

def leSystem112 : LinearSystem 44 := geSystem111.append (fun i => -normal112 i) (-beta112)

def leaf113_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf113_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf113_low1 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf113_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf113_low2 : Dual 44 := { den := 2083418275215, massCoeff := -416683655043, terms := 8, row := tab [23, 32, 34, 35, 38, 40, 42, 43], coeff := tab [416683655043, 416683655043, 416683655043, 416683655043, 416683655043, 416683655043, 2652462, 942559] }

def leaf113_high2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf113_low3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf113_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf113_low4 : Dual 44 := { den := 988347, massCoeff := 0, terms := 2, row := tab [7, 41], coeff := tab [988347, 1] }

def leaf113_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf113_low5 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf113_high5 : Dual 44 := { den := 988347, massCoeff := 988347, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf113_low6 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf113_high6 : Dual 44 := { den := 1976694, massCoeff := 1976694, terms := 5, row := tab [7, 30, 33, 34, 41], coeff := tab [988347, 988347, 988347, 988347, 1] }

def leaf113_low7 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf113_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf113_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf113_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf113_low9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf113_high9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf113_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf113_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf113_data : Leaf 44 := {
  den := 32539462388190530207187427018698881420179715167694762188044418785828771322700038371349779544033970248526014309926562933111962091317521456367
  productCount := 81
  products := tab [⟨2, 41, 3762084456077519381010717131561499577567653215212675157967788707139601636502142865558529637377655564076949076163357470590672539901978294800⟩, ⟨2, 44, 2475838189473940620309424515434741816857763874833637999215955809244046136275125640772708239618101389007162139056122604163426790093594411400⟩, ⟨2, 52, 3046535097121604792890709050865060790009382753210202250600396391340710157442698711070344458767407628362825580329730831076453454856204392400⟩, ⟨2, 57, 4184108508055306759373714493848251058363303612242663795992378933013474597112555678908862399033038696733250687055884740809703702708400⟩, ⟨4, 43, 1623731917818666503196942225691447441908427976081370800740432951600030257608437118271237225868729168724400604456538919183313834392719460000⟩, ⟨5, 18, 1551075678250553352972754506627039063473336858125275385194116621149124238373463238293420809636144654602574484102966406896936748821312986800⟩, ⟨5, 29, 94045050962676522323892260701897707329031493181129106493752243786313891221020461994669346839333331044037537899737109654432396650954040400⟩, ⟨5, 43, 178788943038934487494872100015695641405741190333355334323287232692662672321280658517338428606644684292510923699500219452931918907857681200⟩, ⟨5, 45, 2558668429268306887704391831335733179228829479437351895648821730090550243886772090781465511615092815208378552499514251726403461703563259840⟩, ⟨7, 57, 20490124043812355628536636218551333286227198139723747415938491190111045739928031548195191217325962257920329346607812806979878328192800⟩, ⟨8, 44, 517996329904409325564014391072970584796373173729923848502490651014053067998847870262968934979019765490024412802314673436714474172982746400⟩, ⟨11, 16, 2304001302996290835582066386912504834237383749067095430331686233937036398214324825991409161673863415229198504754997381403251198997773822000⟩, ⟨11, 27, 2304001302996290835582066386912504834237383749067095430331686233937036398214324825991409161673863415229198504754997381403251198997773822000⟩, ⟨11, 33, 2276822458291737146873473273669266943615969444245178135055739453065745051601614916628962845929515979561771763030370141604684028540881491200⟩, ⟨11, 41, 92573506779761242458226805698027330685191740087256531569952422048547955512014451920784051227338072663547619099029985605785517044751345600⟩, ⟨12, 22, 6719213550208683375489102376953507105193946189437190473567903817740613521601584021006155125998810226047637805215762792894732297864396855280⟩, ⟨12, 46, 8987639845411462123452705300622623491098590419885742696464482319651788113428504584235987695613892182770948463908986073397635830356399774400⟩, ⟨12, 57, 2487683128861219022674662725396692133292321626721466923620413067893839280483928710136343960540031203064432002601409298974536376008800⟩, ⟨13, 19, 2380150197610504610077024770349230753223123702173305582985164502559835936333201231524407176821524324158617367005571057767187850310417988400⟩, ⟨13, 27, 953541029540983933305984533417043420830619681777895116390865241027534252380163512092471619235438316226724926397334503748970234175240966400⟩, ⟨14, 14, 5261107192060428794810344896585896548652663244228037589854250661250755845981251005672997480549017221506755553203897930568446233908742308800⟩, ⟨14, 22, 2678563616138183144968907010601001164231134784445451563611687382474830401788942548640856823698329203089630119083366092657644663150038553100⟩, ⟨14, 35, 2891669176791101813068237825994407340161906034462051443998907091374484937216708832444879140508285935738118453378842160181536265563859575200⟩, ⟨14, 42, 692331651767788866469504727720353334805210566822780230783793113831161837499427230854374340561900692366744427942745530647523600877236127200⟩, ⟨14, 45, 692331651767788866469504727720353334805210566822780230783793113831161837499427230854374340561900692366744427942745530647523600877236127200⟩, ⟨14, 56, 6515681034133526149179257726563496084922668872706741847354896260333356567382549005684041400785563483749485757920435195401149362563200⟩, ⟨14, 57, 7900341688787679565477332652267809617281353728969849604343804781409684126175222245487071465106907870805922299691154379933948334711200⟩, ⟨15, 15, 605074976648294815116943181458077397980586921004206689300711750311118713351772145973967657143975191882505977313597850132029923907171243400⟩, ⟨15, 45, 2671979636912579978466671227006223050299974639785105705083458012997431118628273148550459350357571738481777426627176508044604583363101408800⟩, ⟨16, 16, 8216736917409059615433347357059364477562443719123076843618116060227581687103363221719370317513825420372720338471397409505871146427318503600⟩, ⟨16, 22, 5088953773667571359814087833095154249783962145858312678101419931459875652578552442318854313787760911129528962926185470136306468091921715800⟩, ⟨16, 25, 2023358660161315678051039810779055056968948720775648238182604339810337398685889776615179647697216396549904459645108497825127587884848090400⟩, ⟨16, 27, 11556538783338369867182470977337652810084190311101700648946741600649686103663837551239103720939247629547955388431483544304415538319881594000⟩, ⟨16, 37, 670228375552751322843804782757087677360348025554493735259284785789178297888219976316284119596484707337528076484223273747345195493925808000⟩, ⟨16, 57, 16980356432707205660111613115885498430620608236203109823213498603141085984965821728460300477601994801022133363676738556750493441528000⟩, ⟨17, 17, 5594076089152593242588898436449101682933965170508999843747787666480923141055083281325961699264596539241529452550504241728087677954255689200⟩, ⟨19, 48, 3544249690325765618285275758609900111269413015840685102612052921946871024958167411064665322274875432396144970847976342059677355113236813000⟩, ⟨20, 20, 3250675252952090409366907667086583316698935184083144716283541229723911230963506463335422610125654814916712233317452022303660257196548637600⟩, ⟨20, 27, 670228375552751322843804782757087677360348025554493735259284785789178297888219976316284119596484707337528076484223273747345195493925808000⟩, ⟨20, 55, 1885472018783425091413445232524278935947127811349170478336912876368765233210398295799197930503190342417374000518872497092481774416800⟩, ⟨21, 21, 1849698136915565846263653582296953283128074170989400082940922901569797809467727276864993162777328647935745263981604358562931383782221346800⟩, ⟨21, 27, 4755785884835657367363597860417504061392715662867251892999440389624827083746065516561202200936748602180790570406705837447989042949014319920⟩, ⟨21, 45, 5850625079422801808322762482644584118986540794438011850374917612331261077381397264955833772517549247148048917154344584184511317513069780800⟩, ⟨21, 47, 1331164948626248593257274999207770275557291226209254716461565850684461169373898721142728845716745422141513150089915270290465832595776735480⟩, ⟨22, 22, 7590496541561188069476367320742841341822327705854343868669731768083904352240374267149106058856479101397538336182988284384130645181781937600⟩, ⟨22, 41, 216641728582463892969818390165490058161417421043080365158710228695503371254814113516348828271699950341125087305652729297161180034820892000⟩, ⟨22, 56, 2876883359829117392480357746204446860076742909521726743086133631074607032775762565009687634621045167220035042307611507646878448389800⟩, ⟨25, 25, 65406206297660455726767280809762023589637983197327981601684977588069560527584080100815264334491120685903493695093547618962028625588136640⟩, ⟨25, 27, 3647027256510270118513082189610329522074770482765081414963194111464277176366845811349942043059576499017844246821685672028673513961032152000⟩, ⟨25, 43, 728992798297244081394570151184160232371270596837835803085989897862954521358867369351754651874750830862743114554785008848818129640592826400⟩, ⟨25, 57, 10911465003726632712964227860123800242346471906032068266669080493036575277404899841962205101529190956745957514218448679525172336803600⟩, ⟨27, 27, 3339840372897397904229722220234549078459153614145083518003928657631264582658527257347348358429110378132828691981866269545971623000156684000⟩, ⟨27, 38, 670228375552751322843804782757087677360348025554493735259284785789178297888219976316284119596484707337528076484223273747345195493925808000⟩, ⟨27, 40, 1623731917818666503196942225691447441908427976081370800740432951600030257608437118271237225868729168724400604456538919183313834392719460000⟩, ⟨27, 55, 2954193622112142382313573523990847354027429113815361412253286944171634574546121770574028125456183720705675138775557315402864791000992⟩, ⟨27, 56, 1722684646604261911664884877966734646752540664384267510830020138368028163338779979047717146479667764802416192998569765058011046940000⟩, ⟨31, 44, 550274875418592052830891581784497295420150450518669743745855857103685564190638328920331352983246886266690892558777451078358668115503348000⟩, ⟨33, 40, 2418127675479740758169740260632316494101559362634654053238385641523379471201553591449365628909255730043459536691786489919137358799005665600⟩, ⟨33, 47, 5607104083667374802734661170548737318888527387234211643099251009474409570934626753840370718618557302303548799186021006684887468121570555600⟩, ⟨33, 56, 69392161443114389366360387848147461951599828973388383752831363965618662097103820663550254503422194988221950769228820284949831920960⟩, ⟨33, 57, 7931697602796609840297637873190518148111294233271411400742062456583425190691025235792222440109252631474450413973813877942392223202500⟩, ⟨37, 37, 574426780646379339884874639095080285056451965619316100099948803687537183968891336918634577475554157010414120380325731035691959606346485600⟩, ⟨37, 57, 685505506439604557093942532835464571962494160509976230955868121975265990869501412695243997617824115670155062553452784980725493190400⟩, ⟨38, 56, 2487112065916785358660438309621908898388926128231686345635754235896757047690014088459988019607871305854739972059483496933430400543440⟩, ⟨40, 41, 2150804299841510401803983770338069954821304468786334320366709097765464386432122548730966768014262918503937380623838460881539203578108821600⟩, ⟨40, 44, 3583834432680318838195083296434770203697560581200274135821987883361308335291152724422643645261603584016088803468329805704828051599810540800⟩, ⟨40, 52, 885144223179802605188343479611384380120133198774720320963217361854089033176081187633766158205435211613959521216955749675007505266621836200⟩, ⟨41, 44, 6126530838648376041563684604278488300639126424864428052210199163166777507148921517922063210683053882452350629812549913971913959383721689200⟩, ⟨41, 46, 1955747235978230518130435116855630249408294305864143947271108837620463387589055576486035701939628277089891513546035561186683249731964438080⟩, ⟨41, 49, 872195132433235046212097708530177087764914755316945816513190912475958521055979459901077777491384171208414114377355709743581278630909842720⟩, ⟨41, 57, 10451896682270035667291847625341209377747041681349610517772067475881003514818652556199657353570681108988907558745950841037349193857600⟩, ⟨42, 42, 882309859899297091216559712658801701080393075940094111899085584329300606357729930861051898221511186042217682031156180597440597647236930000⟩, ⟨43, 43, 663396282020103501000340921566903297366868433041196143666427652396831933995373697250878573015480785754067035949215900926271340290114128000⟩, ⟨44, 47, 847125558594890205680144375878349639371153511319144570285223120905204147261933166083683151774821827260381007544033199061824436601702397600⟩, ⟨44, 49, 892718453582608414926384696923363696456650113598646662464698939645119516117231271609206968625770440088806258252648558036587359155832592000⟩, ⟨44, 56, 6227177905452899672330900944315954595862316930736902190730744948275415222843739222995652981268338273349696104235462883640711578160200⟩, ⟨45, 56, 634606623491717071870667149898039748546340347688616193327823595089986845465241742281548742931112904533831259332561361980929069497750⟩, ⟨47, 52, 1558233773978769871293335992812851590167220402510989871538734360425629037076175654796183374954813107608531825144376560527806639720877931360⟩, ⟨49, 52, 872195132433235046212097708530177087764914755316945816513190912475958521055979459901077777491384171208414114377355709743581278630909842720⟩, ⟨49, 56, 2487112065916785358660438309621908898388926128231686345635754235896757047690014088459988019607871305854739972059483496933430400543440⟩, ⟨52, 57, 3975245237582802646092028681810885471861771994821462773110586284860487384770024633854889462666602433837229782390220864819629607614800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨12935, 10⟩, 6044152375771829671876879474596028587616049726479715729728137779976953751907966934783574120349397049131636810766515596412317604387366330100, leaf113_low0, leaf113_high0⟩, ⟨⟨13831, 7⟩, 755062254469400675365084161613247228124577712103960317992932379393764346532524504810240302911155782724836188264629656076359993442908350880, leaf113_low1, leaf113_high1⟩, ⟨⟨13447, 9⟩, 265629286800702667135238548594747810088529768495270782423169602857670256020188406940045665358443530948873372353543183187213136663102840640, leaf113_low2, leaf113_high2⟩, ⟨⟨12935, 6⟩, 2663210297350794969975698989817132991773019814340605500857299403651121056452409809164520342786478109773860634273805352267631708731630042875, leaf113_low3, leaf113_high3⟩, ⟨⟨4743, 6⟩, 1221506939302501316023359749012343944202728132496500678296327370805344972939552528264443570626419156918176821771767922685724643049305033600, leaf113_low4, leaf113_high4⟩, ⟨⟨11576, 1⟩, 3943188318062365712997902181405230347826418228350111843965127174804163092804782588766309253322515857848474119637246184227698064874115742800, leaf113_low5, leaf113_high5⟩, ⟨⟨11544, 6⟩, 1336253876164467079678655628752158101250012403667940978172049084297880616438961103724480552982403223114060555152535491449548881160392480800, leaf113_low6, leaf113_high6⟩, ⟨⟨7104, 0⟩, 1553502893450561082310282221297670257066143452522341704945827387035342497305166392846138036435026198742927174441850939091669086355501451872, leaf113_low7, leaf113_high7⟩, ⟨⟨4801, 8⟩, 4933947498249893839112873917977004279495278813936279664746154684658919009848675014873216635057054182317889175075681494727401902492283026800, leaf113_low8, leaf113_high8⟩, ⟨⟨2544, 3⟩, 5151483691342784356088011829381626806699818488671097093064374046308633581302685762154473310809677930788088095387194250250878911766496149200, leaf113_low9, leaf113_high9⟩, ⟨⟨9278, 0⟩, 4671524957225228836623440316251691066037138626630937893853019872038978141147125325022337753395399226217191362801792862735518158394420006800, leaf113_low10, leaf113_high10⟩] }

def tree113 : ProofTree 44 := .leaf leaf113_data

theorem checked113 : CheckTree geSystem112 graph tree113 := by decide +kernel

def leaf114_low0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf114_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf114_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf114_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf114_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_high2 : Dual 44 := { den := 988347, massCoeff := 988347, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf114_low3 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_high3 : Dual 44 := { den := 988347, massCoeff := 988347, terms := 2, row := tab [7, 41], coeff := tab [988347, 1] }

def leaf114_low4 : Dual 44 := { den := 988347, massCoeff := 0, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf114_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_low5 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf114_high5 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf114_low6 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf114_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf114_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf114_low8 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf114_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_low9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_high9 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf114_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf114_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf114_low11 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf114_high11 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf114_data : Leaf 44 := {
  den := 181337396061879184739692772312518635848396634662562649940626993412421154135376675971000794540057538833767410756693509593096368372867956
  productCount := 81
  products := tab [⟨4, 20, 15643909686985417511169119635582285468181446679099472972306209659668276709869926565131927653947479926333051780136717536994630853992430⟩, ⟨4, 45, 7202078574112287679486639058072501298331379447316099198251007430435019035634391403995132746959904740970799056777008664222991200784000⟩, ⟨5, 25, 6484620970846909527786160320758288982376070188078234426716787862402309186492662225446721714554800499798214060252651168202105475984000⟩, ⟨5, 55, 1145788900139772602094867758612733728695358051419664725973542090425699217330632103388048917857188719946912536252156626803568000⟩, ⟨7, 55, 53113377267734386289950527069759259094756346021540298524083701891917020824943248431587186688615418811107579928663897410433238000⟩, ⟨11, 16, 21054605187528027148430294828336887728626231273131670188530837343505637034474812805474588930935164599654922986648172882436323107656000⟩, ⟨11, 22, 48219276472140227650679838834075981408104989615789253108083512776903493607968713516899928158932394189224901014617783226562390231920000⟩, ⟨11, 41, 24690289209294839079772189727605397810013968504838685622882552615608176308164084722266036512793655244535054027380205233286920233936000⟩, ⟨11, 55, 24981397433588445232061401236210964175551672140289478920746005821445480492341338337917792549371481113955983098426165337970288000⟩, ⟨12, 27, 12193523565547031064606304429147074290142645079312705763336955525743145894917492390311087198302748937831144975383630768087399520832000⟩, ⟨12, 41, 1434957777195507018085591601135781092293289917363738118905357701308776069516595722356625174642036316853150961304046737937500536965000⟩, ⟨14, 14, 24690289209294839079772189727605397810013968504838685622882552615608176308164084722266036512793655244535054027380205233286920233936000⟩, ⟨14, 22, 181378663037512087086018778383562730065871845554776498229637213445429295186897699305877422074753390450238281508831507675300067872376⟩, ⟨14, 27, 25704361428469776812589487555355197274804193681415431884838806695859241433672129043347898138338304834265305363527020049793023590696000⟩, ⟨14, 42, 7645938957084818659363789252702878550786166791536245827010468014093038204599903015236050579263608965115431070629899620972836584784000⟩, ⟨14, 56, 29447951553018641989822060840271225102720933120965671437903008785188109619625559698736356942063770552606298437634950197322760400⟩, ⟨15, 15, 25950260524945253423451481847045872524484676698349047186469179634511721449932652762136076953466223031284091480932218718604678385355000⟩, ⟨15, 43, 11497226728060875465561846061471735894885865619865614095430555606376938929879854163651246426596389777173574128428663874499895012675200⟩, ⟨15, 45, 9392823621585447366954543880577355664125506287658068658320498553424017072178630856911509357442586291173053863850203076042324943390900⟩, ⟨15, 57, 74700619001079295502209604916323378424386151525422346899037208371475516754400630030283598477086797219462245839574862681948476160⟩, ⟨16, 16, 6156455925555240553833535558711006503541342016219567825026850586920576599033081177484090044312778265934980834503419320571542773736000⟩, ⟨16, 17, 2551634181066993018795105909264657398347552340747148861378249192667235102277576074643058692728066454165134089221545242794373756704000⟩, ⟨16, 19, 2654321898109932981746616269027747269256661154460143876531276294323355539320454136183572030362244738296169973299973283053171724961600⟩, ⟨16, 22, 55757960812260702348435906356064848975292317041747817803278511545192723793785076457335343602566959640231209260916611715493216490536000⟩, ⟨16, 25, 7645938957084818659363789252702878550786166791536245827010468014093038204599903015236050579263608965115431070629899620972836584784000⟩, ⟨16, 27, 181378663037512087086018778383562730065871845554776498229637213445429295186897699305877422074753390450238281508831507675300067872376⟩, ⟨16, 36, 444011415024509393111429078050337160503970246156123618677202480894563758107460708215122208261330209180509869054667093452386947056000⟩, ⟨16, 52, 1175874638816934114009846213183550924252005481716541317534114835950919255668704695662090256562420683632014790981079466290438041312000⟩, ⟨16, 56, 8343941839058650873715982786585745179230273250084453309298767682835236727125651625175237578367904076726569306968930587988096000⟩, ⟨17, 17, 43517591314860958623202307634151497506646907999406082908575961467676259467918678771190370497788817122676217724646387372645254379636000⟩, ⟨17, 22, 1810166297779561747365456870095436427803112231085593794706958218018256438990995003052668882981570762976429955177959158436128421880000⟩, ⟨17, 25, 6164503580359887927106520572513243113349892790096979024798127515792368202430510041768382972475278629681301070888391110533074202198400⟩, ⟨17, 45, 2456169395299642845956504290610745302975347908554265080193003932073521705655906344767090090595618829013643395432093333103021752438425⟩, ⟨17, 57, 53893695815654120647539832771390855485621428978359888500123948964718549019490053926894705822179178463900037726131389277631998000⟩, ⟨19, 52, 5166708542297945509196936715573750931411641777422418990049635765312078873389889485474769144558192531566008018992201867812145861432000⟩, ⟨20, 43, 1458320908844318288128794198058795819625100265767047221946831866897923981402192557233185303113595099097393218161459358193367379878400⟩, ⟨20, 55, 1009723184809098093180346552981968925516954688137824669106441035212376843516494682582223759798953103960552909067696027838816000⟩, ⟨21, 27, 40135786379522021688925557973629963243113116972822369015748017001830182610885464296221968850882551937598071966283151033349349964504000⟩, ⟨22, 22, 56558937936428500274134887883046442708712726033209875792037410644273651187312185805058550969546756161902259825334556156813999659128000⟩, ⟨22, 27, 11461239489832759765716332034267253755416174794333921151922913186621911330766855623139696680751718754628898430347427265339924048104000⟩, ⟨22, 44, 84248327859753483632284290527592347630028541898312379149277512495249118645050493853724313946653918575607838144016907684407844025947375⟩, ⟨22, 52, 42822099550240302785572954462333670327627816996650082350009328547496197235441247868687478210321695981467382608597940753734344382352000⟩, ⟨22, 56, 7285290602135005140309622372654541380788442725942700298858201123859323451123661720055500760942798753675833726654253118640716000⟩, ⟨22, 57, 96583684257444660658673535432600099436597542971971126344308152266520697167544899510563988928636520544623723523532955694681000000⟩, ⟨25, 25, 8659989216645139436467740081973817350625180954869965432714774116757897382928802619378762857680533231045859594586119729855175654384000⟩, ⟨25, 36, 7399338764082606063132565226944504678419458134556781831543777535953705556787667649507551737359186430501352488330992467925421178894000⟩, ⟨25, 41, 7661189568638314132461194440699587331187828745713896440533778815012853017398002082613618672640058730738681373129102752916581536320000⟩, ⟨25, 43, 3493650010353362833117536662283712296613903927218808954663959167488204722701079280370030601760899976569597717666096456025041435744000⟩, ⟨25, 44, 3569567784256080434657196130549820025896616886686868353842798788593934468622832950669174358174728471345402834122145292502830364032000⟩, ⟨25, 55, 7503623375428592576219018119341763817108327114388711654618397237435434808200118924738517397220900038047975692531403454544005000⟩, ⟨27, 39, 6002459352320543889177599860175457253978492730589725840693030085244422718415319545374360730531407165979108596695143419470361958366400⟩, ⟨27, 41, 1995913761073035346201031949200140083255811230313909196474687355658094032317993940092186212652031806880201172036660332052820554304000⟩, ⟨27, 52, 1175874638816934114009846213183550924252005481716541317534114835950919255668704695662090256562420683632014790981079466290438041312000⟩, ⟨27, 56, 15984779952861161438185131560404081319795375711124250209547199909968302947293031488005437165906883329096386967064680523394128000⟩, ⟨27, 57, 71849862506299049733474095271816856580877563489148955293526629794789962110291010027206515242129168109500517803810820518956170000⟩, ⟨28, 28, 997956880536517673100515974600070041627905615156954598237343677829047016158996970046093106326015903440100586018330166026410277152000⟩, ⟨28, 33, 9658075774095425297445089370796737490195518932629206508500384102525521575447161837373664647217965412685744489288152698365285829200000⟩, ⟨28, 40, 13187700473749561653251101905654192175495423965521157405526836383282003548889295313072225630303460422620064725088908355738361099256000⟩, ⟨28, 41, 15031380914710946443592716440626745585569489963103024715163304981665411203334063478387631663653595893666155926146257542151939326440000⟩, ⟨28, 44, 26055509500934364403225414712115358773382481154305309879313140906971468907694658363539184240137179697194586096480249988990766988348000⟩, ⟨30, 44, 1086099778667737048419274122057261856681867338651356276824174930810953863394597001831601329788942457785857973106775495061677053128000⟩, ⟨30, 52, 23825163365096926693502466652078155220517064458466404428469294986475881994889104569839830865751504677785536977854986177687720779846000⟩, ⟨33, 44, 2828149631562038779927527729473431341983448735261587810233428484076340361542063918490812194512786753382093786520241803668919977220000⟩, ⟨33, 46, 3562265067839844590887439182655896498838726917606085071613169494836581902197663488822469827982063314898296854510602442068086439392000⟩, ⟨33, 47, 6071252319247266513339540699031388454087760520661974836138484132064578918389881148313888605012665789129314862220301512143935326272000⟩, ⟨36, 41, 981486271848009129253348367876421699490648514906799232844357215613794887374987550356479556681565965639817540632205128113095605370000⟩, ⟨37, 42, 8776386921169939697710586050817551454800250591360153140143736134456256218720856418026326874584841473398626524620879403643551671244000⟩, ⟨37, 55, 38330894751680969124806895559860724091102060802636971314127331165487816737844808205505403889707457490577197116600492179331576000⟩, ⟨40, 44, 7736530650889141155327815191715945832193585829350656322591160763075183207024072482241217055321234663754239495637362886624173511144000⟩, ⟨41, 44, 66136853961239163461853188703274702792311807098631918256904301000223608854734648893240669756525931395879568501391000969408195480293200⟩, ⟨41, 47, 18049818409072804782831965810014737700729965212975331134502732405977187142385450659080034721031284001115945489956533530794424230018000⟩, ⟨42, 56, 2648148972430598198739562197462849745816488671973477584115176555303499729623880834022072247492336528938162907917031582827644000⟩, ⟨44, 44, 2815710163583628777531986210352849625860882466568328562426450920239523340546924180686324792881035815527631795738652124325486176544000⟩, ⟨44, 46, 11523422048126562076621269274686323384108757659134466215351792467943411384173932611555109407544688084513232624449269865012710792400000⟩, ⟨44, 52, 241195030634989477508003694658992992108872135046245343390475017879560232961300132055688061269618870279572182857488707015026686000500⟩, ⟨45, 57, 18548259074395339895029167202426999204641336462248342889268581863841768606136109092263825721918984596453959201083544113517400000⟩, ⟨47, 57, 16775773569388869330293903327241802318029582580692368066438944017507356606157214555175997516249623685250765436307102631641555000⟩, ⟨49, 52, 15144938066750512241774927817315377063154309171571795080804697742958310930118694574248214169263702582326059290995871416227838669264000⟩, ⟨52, 56, 3706558433321800368059226703350890815974282699776681305535206992334914549329091632852723916233254339059515338208108411277216000⟩, ⟨55, 56, 1565435252480899709440338235452776415192352478040252952647780096523177731974703963828006689804409682671418316166700300800⟩, ⟨55, 57, 2284043695575879525920476643168427503618045472028231889707994388335916239742159584376078736959744804548874764051728608000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 7⟩, 14853385323717829507620914954132588044610035795143173442104085530133194876897043426432868474403103485544311403837412969949601867288000, leaf114_low0, leaf114_high0⟩, ⟨⟨12935, 10⟩, 5547485704604757982684084977156838818504059106063642897980925411229885358109903037280825409201234016430160205722240261345613778011500, leaf114_low1, leaf114_high1⟩, ⟨⟨11576, 1⟩, 8543197896694409898979145358646070619044688377580052452845231068081814628368369894842052489028239405264846592807281158619206095438000, leaf114_low2, leaf114_high2⟩, ⟨⟨11576, 6⟩, 498978440268258836550257987300035020813952807578477299118671838914523508079498485023046553163007951720050293009165083013205138576000, leaf114_low3, leaf114_high3⟩, ⟨⟨4805, 1⟩, 44967422283842430908181028251498913111172886834711644319826863233559009954821559395300725273108577665699673785051405397037787209624000, leaf114_low4, leaf114_high4⟩, ⟨⟨3384, 6⟩, 16675135150222885425650113496553347764120476123584290966273098655466886815569627194250021061711198799457390396779670866922748175363600, leaf114_low5, leaf114_high5⟩, ⟨⟨2544, 3⟩, 26147151727714185543508018128131197809192451180127112794864241695471597940448075013745607127619988001172438153776924475195002197080000, leaf114_low6, leaf114_high6⟩, ⟨⟨11326, 8⟩, 3802018830626024020298790668952609631467104037523058532557130244848702858418324153144162978139096963815105777620389186781875652072000, leaf114_low7, leaf114_high7⟩, ⟨⟨7136, 0⟩, 13878069860468512508175719493747626530013573730014779885795833547365472107817889851246731550884425199168072549028553190883745894592000, leaf114_low8, leaf114_high8⟩, ⟨⟨9246, 0⟩, 23760604857914083408268459968246717638629211767675721268082474961351237669483598609069942291792694148981214877656927505464308891281256, leaf114_low9, leaf114_high9⟩, ⟨⟨9278, 0⟩, 8386325280229053488923448893003438056809128342855257445026236750702644831222151688336267902381070741247576456859951430148282708077600, leaf114_low10, leaf114_high10⟩, ⟨⟨4801, 8⟩, 14277620705576753210852790135149252804019066559705438636152200475296183586140635222328543428624902455266570264543588067734990765464000, leaf114_low11, leaf114_high11⟩] }

def tree114 : ProofTree 44 := .leaf leaf114_data

theorem checked114 : CheckTree leSystem112 graph tree114 := by decide +kernel

def tree112 : ProofTree 43 := .split normal112 beta112 tree113 tree114

theorem checked112 : CheckTree geSystem111 graph tree112 := ⟨checked113, checked114⟩

def normal115 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta115 : ℤ := 20

def geSystem115 : LinearSystem 44 := leSystem111.append normal115 beta115

def leSystem115 : LinearSystem 44 := leSystem111.append (fun i => -normal115 i) (-beta115)

def leaf116_low0 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf116_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf116_low1 : Dual 44 := { den := 988347, massCoeff := 0, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf116_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf116_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_high2 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf116_low3 : Dual 44 := { den := 942559, massCoeff := 0, terms := 2, row := tab [12, 42], coeff := tab [942559, 1] }

def leaf116_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf116_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [12], coeff := tab [1] }

def leaf116_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low6 : Dual 44 := { den := 7, massCoeff := 0, terms := 10, row := tab [13, 28, 30, 33, 34, 35, 37, 38, 39, 43], coeff := tab [8, 1, 6, 1, 1, 1, 1, 1, 1, 1] }

def leaf116_high6 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf116_high7 : Dual 44 := { den := 1, massCoeff := 0, terms := 4, row := tab [28, 30, 37, 43], coeff := tab [1, 2, 1, 1] }

def leaf116_low8 : Dual 44 := { den := 1, massCoeff := -1, terms := 3, row := tab [30, 37, 43], coeff := tab [1, 1, 1] }

def leaf116_high8 : Dual 44 := { den := 942559, massCoeff := 942559, terms := 2, row := tab [12, 42], coeff := tab [942559, 1] }

def leaf116_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_high9 : Dual 44 := { den := 1885118, massCoeff := 1885118, terms := 5, row := tab [12, 28, 30, 38, 42], coeff := tab [942559, 942559, 942559, 942559, 1] }

def leaf116_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf116_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low11 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf116_high11 : Dual 44 := { den := 1976694, massCoeff := 1976694, terms := 5, row := tab [7, 30, 33, 34, 41], coeff := tab [988347, 988347, 988347, 988347, 1] }

def leaf116_low12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf116_high12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf116_low13 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf116_high13 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf116_low14 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf116_high14 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf116_low15 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf116_high15 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf116_low16 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf116_high16 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf116_low17 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf116_high17 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf116_low18 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf116_high18 : Dual 44 := { den := 7, massCoeff := 7, terms := 11, row := tab [8, 13, 28, 30, 33, 34, 35, 37, 38, 39, 43], coeff := tab [7, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1] }

def leaf116_data : Leaf 44 := {
  den := 390446970125195078810813490048550256493315181771175517771586246198539575529498697010125729491810103272789423444
  productCount := 75
  products := tab [⟨2, 52, 26237981323864746740497010529046490082773337015268717771499786511376061021866773045768256314025621022209380000⟩, ⟨5, 25, 9267859367920338884121838334486361204785365002019820615506768166319533028329778300373536002283351611175333000⟩, ⟨5, 32, 10488994276169524328151440382171309102040024701394002692767285096442023154112870913734258201071278824706056000⟩, ⟨5, 44, 25422443192328693971545960561866650322137714453620974931258409157959111750150676081669541489861459667401536000⟩, ⟨5, 56, 17588463930933515413715382140965653925183591929531391194337840446802883497798143750638516885818176804000⟩, ⟨7, 55, 112310379198303111226635644241150503024894164249394080398120938305795002040841604109230332145557565624000⟩, ⟨10, 41, 60113217160111229598709572061435107136253700691329704823102246443583492373752096786831913117617362330736864000⟩, ⟨10, 56, 14690364760495606623955461220011085948874931895688150599816264464091044739638222337181033989859499944250⟩, ⟨11, 22, 21373107109881045970434563265358951996931701218423061477090027824141537093981743346038580060190322990071068000⟩, ⟨11, 41, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨12, 22, 49176747067575452643121713737784045373793951580888867517946056560146628241105113575303023826844870800196672000⟩, ⟨12, 41, 20098829721216051359731147569321290902263686511633610657317722642214399381061422604540344934650520535378484000⟩, ⟨13, 15, 11047370656100381755323922720575307362862910113395435450670664828665014952748259594451917498837202697449842000⟩, ⟨14, 14, 12087044275830533043772743620204434649592570749446614864668207663178115934943754577536342035764808294356172000⟩, ⟨14, 23, 11047370656100381755323922720575307362862910113395435450670664828665014952748259594451917498837202697449842000⟩, ⟨14, 27, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨14, 28, 35939272313451881311437416113994350295554019601634255481465692230337337646792292082206749510283687547714064000⟩, ⟨14, 41, 2801486338628326473838123943495173637472412612487837698016962851288257380361998844526084341810391114664314000⟩, ⟨14, 44, 14100967909154948140895121940000884931689275525144036929920082310042044263715895661883892505357611762700072000⟩, ⟨14, 51, 35292986423949381135151772404490132021201581435199401982251069072890041741751522513921134866689074319761400000⟩, ⟨15, 15, 52400649285742728477660836324973812853503708645563180362908106058756923408788483506789755053263455191392728000⟩, ⟨15, 21, 56179837567035087780033555916096983611019982769802831245092813913746948314225105800571059579756541069523744800⟩, ⟨15, 27, 175622164780974696288398004118610530085406241431709736433078221266716014071299571443756555977805196882936068000⟩, ⟨15, 44, 26315085158351471147513164233280507426145358921795868713957089254797563707670011618245016963522325526509736000⟩, ⟨15, 56, 50956359338059541006158831073295318538388561621986764402441281612967079861570468225141184288972899752000⟩, ⟨16, 22, 13240855829337861443513521125972213709446726277927591110030421436437037369870143792536219525969510243438300000⟩, ⟨16, 28, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨16, 44, 36903023327923423475618216775432651226323240796011561119284253662020817813752064672811864667664796937863964000⟩, ⟨16, 55, 35599288709802790244685456675913962105754096609992378840162301045326071499541105112228320358574737340000⟩, ⟨17, 17, 53665480627731902033212103626625228503730072647691791060845477740977132731984195764488432778614271296388424000⟩, ⟨17, 21, 67513204675445775956612133491717225507841056852142953472795309379239060117241901508603435725739981730416168000⟩, ⟨19, 55, 12229555283549738142345495681379550552177090383687727958569417080416205983266762156951295482016749476000⟩, ⟨19, 57, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨20, 55, 11503185352373739988830971666037761141882163256387029096381399161305249145882556980296278503073435972000⟩, ⟨21, 21, 1040907812930347080946076274116428960411971975128814362463191530523103631103391570677247337668216431937496224⟩, ⟨21, 22, 10954901280840063444225691954327261954114180683593504183973766107794849884212208184749464225828717987525348000⟩, ⟨21, 27, 58981135255234776884667490873333855049576586208768075102846109809283941321703194980662493425061581662775232000⟩, ⟨22, 22, 109257967206504732479686833796311771861424091887025670222661551200242037834117954936517289330605253471908246000⟩, ⟨22, 25, 48026178541616144768781660553146755045185879742527102456580499281334297115699676526666189336131713646330814000⟩, ⟨22, 26, 71194166450424682423198613088151980782894309619659472904322062229174540806599895164245690548061972939121204000⟩, ⟨22, 27, 67676472736662666756141704063777889624100526906445564673571596992903130377947019066683446870207024727479830000⟩, ⟨22, 40, 48026178541616144768781660553146755045185879742527102456580499281334297115699676526666189336131713646330814000⟩, ⟨22, 44, 137725233932054606916768318718787104222699217001732978945655369326525823219575804255513301761859532470706196000⟩, ⟨22, 52, 32720390223459847733399387011038867852383416573559247226189462219808304814790791699270024044175044274304412000⟩, ⟨22, 56, 68812872479029916799883443723717588619675986552094113585098197518458411267820532196606886305542413780000⟩, ⟨25, 25, 24892808959155179513805419716827761773759845402503871286857192300501630255355870329968092708822679257664004000⟩, ⟨25, 36, 24892808959155179513805419716827761773759845402503871286857192300501630255355870329968092708822679257664004000⟩, ⟨25, 41, 1760272513410958986943759200873329696299839867748840522767516680704233874470222498326799330893263413648528000⟩, ⟨25, 52, 28233578737634270708784215816303828001989480955704063505387944786002667376369260456084923481528832611393052000⟩, ⟨25, 55, 36363010474511362215332687926400697624977886917888409112857824458755212133787315671729412352426513712000⟩, ⟨25, 57, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨26, 26, 7595813770032262482579475513822589711114390088777834536893559817330756226970695245482615707308606395219567040⟩, ⟨26, 36, 21834110802049232434228483489599751310011398450904068390709068919363047056535182775336095695951457690469741000⟩, ⟨26, 55, 2415551664208960690824852358005890718886570469740803255713117458948910625944757123283418319707571672000⟩, ⟨27, 27, 113934983211949212890699339276969502911268270723398937724830369054886606618403371342570144573536334949955132000⟩, ⟨28, 36, 9284208776136756538945096033354911875442873097710469365299924457871529284660550462348767618809065900166396000⟩, ⟨28, 41, 48026178541616144768781660553146755045185879742527102456580499281334297115699676526666189336131713646330814000⟩, ⟨28, 44, 16155611916308791476633026283849781928957508959776324384024835170001441537485883857307076502527391216653396000⟩, ⟨28, 56, 2532895278349613840507247136230249856337253438837158920952738768819542299655112166480609326342456376000⟩, ⟨29, 44, 29826677363867918847707335097190032503499196961747587628721019769972653881284891352462652117569324669305332000⟩, ⟨30, 56, 5980193184262265168562236920919073668030916061370043084126682869342890483662250385842305052086521552000⟩, ⟨36, 36, 11047370656100381755323922720575307362862910113395435450670664828665014952748259594451917498837202697449842000⟩, ⟨36, 44, 10160705332291891245677534129119154711179769822298621759402086523544395531378008824398292883963067123034128000⟩, ⟨36, 52, 53395624837818511817398959816113985587170732214744604678241546671880905604949921373184267911046479704340903000⟩, ⟨36, 57, 13810927685528348141044308106293401011052700787323654250559105502750676669667904918203700709284994557829908000⟩, ⟨37, 55, 47326113225973121148817136522097384917061328434460456575745176683786424464095822090374120006105239052000⟩, ⟨39, 44, 39279540110579135130040614117601092845734791514294881602384586057475608720882700780273484440310054035377216000⟩, ⟨41, 44, 43278683053607181403941337623177749953163013891283326371070863209382773574661269996175528964883199195695472000⟩, ⟨41, 52, 47683632055402973523453067954907434621145023008386737484997055197968880828244855332871060567897698764182177875⟩, ⟨41, 56, 1338777084084574987897418879656182709626533202316407813283748239338346441789690212994330683804929797875⟩, ⟨42, 55, 22586592154306826067394146435765865422922221426620501030748880161495328524458942218936864925697024335000⟩, ⟨44, 46, 7041090053643835947775036803493318785199359470995362091070066722816935497880889993307197323573053654594112000⟩, ⟨44, 57, 29452245712943673693771021337549863693749207042754430527441913275615985538010953647180665364103206386561450000⟩, ⟨47, 57, 29452245712943673693771021337549863693749207042754430527441913275615985538010953647180665364103206386561450000⟩, ⟨49, 55, 1053180525595106861199635628090568353434544724806990219490919212101725032911914105751570387392501248992⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 19
  halves := tab [⟨⟨13831, 7⟩, 43156450164810182192690043543193527442823095503484258839748658753123727279657942596148249767184715928101638000, leaf116_low0, leaf116_high0⟩, ⟨⟨4805, 1⟩, 92396190941930465589981899117538934307580702766580005587427378567016488695712716608143309990274786196853224000, leaf116_low1, leaf116_high1⟩, ⟨⟨7152, 0⟩, 21974720495196216153306054675791278053141630586052747652000710088821076656627155380964110461884569118680475840, leaf116_low2, leaf116_high2⟩, ⟨⟨9735, 3⟩, 2065293279623704525686659274040533651611055506207965004887284782783935775998792798962792336643286571304556000, leaf116_low3, leaf116_high3⟩, ⟨⟨9230, 0⟩, 32528369154073346279564883566138405012874124222775448826974735328846988471980986583663979302131763498046757000, leaf116_low4, leaf116_high4⟩, ⟨⟨9223, 3⟩, 3797906885016131241289737756911294855557195044388917268446779908665378113485347622741307853654303197609783520, leaf116_low5, leaf116_high5⟩, ⟨⟨9262, 0⟩, 2461162861594452429727481732620812485211156939932568637602123732321335823857325592711019871535820693420940000, leaf116_low6, leaf116_high6⟩, ⟨⟨9863, 3⟩, 7058597284789876227030354480898026404240316287039880396450213814578008348350304502784226973337814863952280000, leaf116_low7, leaf116_high7⟩, ⟨⟨6640, 3⟩, 17157821092258468367243015507413664182614922666958478502140519733897312600605355560613967104421149976991696000, leaf116_low8, leaf116_high8⟩, ⟨⟨6608, 3⟩, 390340429848880155354778602793660860154489490673305385923696823946163861663771839003967751625581161976561084, leaf116_low9, leaf116_high9⟩, ⟨⟨9246, 0⟩, 24371708610906918058405109137167143332908709387457133864319439158773574444263699917669688419724100747781256000, leaf116_low10, leaf116_high10⟩, ⟨⟨11544, 6⟩, 10686553554940522985217281632679475998465850609211530738545013912070768546990871673019290030095161495035534000, leaf116_low11, leaf116_high11⟩, ⟨⟨9278, 0⟩, 26474193191643291293778359495469111966313955992038062452238112665118369166470329774717055709621435276012818000, leaf116_low12, leaf116_high12⟩, ⟨⟨2424, 10⟩, 8394417846212476459242550597713136777515903025232373890832189762283093799220899763526188207001745418850776000, leaf116_low13, leaf116_high13⟩, ⟨⟨3384, 6⟩, 19693760367537291149852995483768141715427024755833001359669050626003092632454206625038476472700731328701012000, leaf116_low14, leaf116_high14⟩, ⟨⟨2544, 3⟩, 19774084592141851841680780283366811557978191016884771323388896856441938280839505521984181946584658661426600000, leaf116_low15, leaf116_high15⟩, ⟨⟨4801, 8⟩, 52866143560237943118550719858881712043186888347219467852374523465806979409008059827995632409401530286250388000, leaf116_low16, leaf116_high16⟩, ⟨⟨3352, 6⟩, 4319119555727581248738905701727920997560049689331179927233159877689226685076313571274885218540317144968864000, leaf116_low17, leaf116_high17⟩, ⟨⟨11294, 8⟩, 880136256705479493471879600436664848149919933874420261383758340352116937235111249163399665446631706824264000, leaf116_low18, leaf116_high18⟩] }

def tree116 : ProofTree 44 := .leaf leaf116_data

theorem checked116 : CheckTree geSystem115 graph tree116 := by decide +kernel

def leaf117_low0 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf117_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf117_low1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf117_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf117_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf117_high2 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [43], coeff := tab [1] }

def leaf117_low3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf117_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf117_low4 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf117_high4 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf117_low5 : Dual 44 := { den := 988347, massCoeff := 0, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf117_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf117_low6 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf117_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf117_low7 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf117_high7 : Dual 44 := { den := 988347, massCoeff := 988347, terms := 2, row := tab [7, 41], coeff := tab [988347, 1] }

def leaf117_low8 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf117_high8 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf117_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf117_high9 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf117_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf117_high10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf117_low11 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf117_high11 : Dual 44 := { den := 988347, massCoeff := 988347, terms := 2, row := tab [8, 41], coeff := tab [988347, 1] }

def leaf117_low12 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf117_high12 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf117_low13 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [43], coeff := tab [1] }

def leaf117_high13 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf117_low14 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf117_high14 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf117_low15 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf117_high15 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf117_data : Leaf 44 := {
  den := 398252116373560385375467887169384661328427017626197786406075662442619075138661795237285318485182471389283194509319376759180214225176100
  productCount := 79
  products := tab [⟨2, 52, 42860128130490820542240747471501116579083872525906825081034437524273868903201730235403812574624853496275486579843838672780115457008000⟩, ⟨5, 15, 2413588023509962873969617850036552777054470599312429796229969587856836556922723697599760152560945032744806441238680814148981249220400⟩, ⟨5, 20, 41239275569210837734932658290472267246524609326323039056396333161046253048740548051374582099087010051873190259946190966626755760791200⟩, ⟨5, 34, 16377918730960462359079549696676608130012479066762916474417650774742819493404196519426943892377841293625472279833905524582372762567000⟩, ⟨7, 55, 35155616794648103916447288360855666564230287184379452368607658643168265398020327733789809205349312010968580740204328193143186000⟩, ⟨11, 41, 9159566549220309106714699740888717788921715924390671076692734585916694733521736432391089778968786399266540444500793689695383840791418⟩, ⟨11, 55, 14127380248036943260045128660020212161774999317644041189870830929894189202511217535611828816455451719229517612181077945344945875⟩, ⟨12, 22, 10895814606816521866073514234091141127605681228086208382433515239298988560663458552775935025240928328396527026111691773859970071720000⟩, ⟨12, 36, 19362043149925227033170636012447926145210449227633414718927711831868103208020965795109678129936420925665519075572179790852600960596800⟩, ⟨14, 14, 38212128228283670088634429529814088944070778903657059442561437552875853135088399170395003314907915360997235411514946622808458758272000⟩, ⟨14, 22, 79568436497941396553004419785090572725485484064682361806436798611726132878069912259727032740299829468047911142642655153194577628666500⟩, ⟨14, 23, 11062278441087329839027415146000866894832990246848636566054027277677167552562483613998900699237664733413696189010620398182830725593500⟩, ⟨14, 27, 44203636771785753765815611600874995361881465652361252794263163469279370446416172961179574428197369458902827114977689730868289682536000⟩, ⟨14, 35, 41050382648854187836390889939376710886850132482281687498128197608729730195051144013393511028496394432426728026690013043859179078106000⟩, ⟨14, 36, 11062278441087329839027415146000866894832990246848636566054027277677167552562483613998900699237664733413696189010620398182830725593500⟩, ⟨14, 57, 22174839965997783904595863997210828639187948631182948752862845588434685866727523971697796401653682488342909178880379979993765227212425⟩, ⟨15, 15, 52228462148084442518686812492594256814949199853973890672517374688049577953081889849699727891482744970871221351394404502895987688048000⟩, ⟨15, 21, 50969542305351178439204813812631980573462583048619997829941763907386266880407347709551248955531902355319078003973848251013042592325000⟩, ⟨15, 27, 58507161532861877815300551216626807132672259527777233393796855379714797277997135558483074809301426812276882066322836772611415837583400⟩, ⟨16, 19, 12154603960404750200152204792374381579241992874454875365215556003480119465293069967266296639018762687341439977871633184358873256846000⟩, ⟨16, 22, 37280365671505759149145253685861952310780782109423819264455202059132304747622466804886163149413275423178315350630504866122755528982500⟩, ⟨16, 25, 11668237642318865104095158905590723297989447037440345320627687370594515584104122843810305450915651464033809483440501515535520816294800⟩, ⟨16, 28, 66373670646523979034164490876005201368997941481091819396324163666063005315374901683993404195425988400482177134063722389096984353561000⟩, ⟨16, 36, 4277062308964552348263582944277184813754043961788732992125900761297616094308167888944682370588309515066870602911027457053982285313000⟩, ⟨16, 55, 3730902352138580828739776328894226722272302557316622794104374029794922752354009139839516788886785961278004651204020584599953500⟩, ⟨16, 57, 20649586423363015699517841605868284870354915127450788256634184251664046098116636079464614638576974169038899552819824743274617354441200⟩, ⟨17, 17, 43652161133464336970192498215247940192089708562606761491680309999602988318711992675813537329200902995258092887495534117618590047030000⟩, ⟨17, 21, 52117021617185258075190325694957142468971356611042225187440879578473369749768059359266513678343023608913459143674501790585398809624000⟩, ⟨17, 46, 13118560786607092326752511137845733917637240198615794892449952348115982227038804097542225770390077707389418539438476895727403966350880⟩, ⟨17, 47, 23633049396868386474285841448274579275325024618267541754751785547764857953201669538997651493825920112292896403795416305208774731949750⟩, ⟨19, 19, 11995241683106743198945389917350337596806856894173220372829668132421025056995464159757844131703491879605212735071757058270539341005000⟩, ⟨19, 27, 486253997410432080836369896527510632739911659202137871035341858359435936376372906109841788977479768501700931385082215304739812114000⟩, ⟨19, 48, 14394290019728091838734467900820405116168228273007864447395601758905230068394556991709412958044190255526255282086108469924647209206000⟩, ⟨19, 55, 12398075508645130138581410569863891877089497728929084977331458314395435607822553449312855790762242579016138533231822250362922400⟩, ⟨19, 56, 12726250222115266205028427840963098964422234464021053719533385318501043496476575110691048657647417169222523720076681733738195000⟩, ⟨20, 55, 20245631881457887144190845078852495007624700641909320750360500249916566112038667244129142574988588525170348769033582289961512375⟩, ⟨21, 22, 37006650582222450823694668619356648704150911406564393496577780797973882583440283093081855771050603881155849553099942366888286946864000⟩, ⟨21, 27, 69473539880015483549496348966368081652714878308505448324174468013104409409774278960443645600157421924680520571643621511664700655787750⟩, ⟨21, 55, 6118356134960449254939850118533699353661303109178669918314331380748289806463407613272613215614772639319244070087287553053286000⟩, ⟨22, 22, 142629940141826176274623091057492062499174650909066525382845486509769194520765382290754437989366107870653853479235524168119877846284000⟩, ⟨22, 25, 146312763031023661812537782806960370901002761513063718669269324285773924125862921960335825306705463481354872222534628916111600545806000⟩, ⟨22, 41, 80439614094793961346040409472244714241898167490329820857796834111851191872275543100468827601079177995286347122739478127183762494713000⟩, ⟨22, 44, 61108118486674477565900919574777231323023156979460318066344376151845063348810713241421902401216828569128685002342592011673841544719000⟩, ⟨22, 56, 45994923587574060846325528065212455902808055495788496936723698432131872647012553488664660920651779115903986994383470488821891600⟩, ⟨25, 26, 55598724112997359061085839759770590757147626305589900663154656577416413543398456605423046371493198075728576949962468754503318062398500⟩, ⟨25, 41, 9250120359051019083000919266338133198124407492474899035673538701627362598964228352047980535792863909113653048023550553003736205753000⟩, ⟨25, 44, 35992719359339533820275788055209817651993052814819470576432345311626002882389888376742778951455492252156515880279452957352883643622000⟩, ⟨26, 26, 34027008369420520897261542790863426018283754809926818804444666183234831838894728078502947720439905445816812328222541224790226155939500⟩, ⟨26, 57, 20649586423363015699517841605868284870354915127450788256634184251664046098116636079464614638576974169038899552819824743274617354441200⟩, ⟨27, 27, 20649586423363015699517841605868284870354915127450788256634184251664046098116636079464614638576974169038899552819824743274617354441200⟩, ⟨27, 41, 54710565580840851727841657016004287390420028441283352729238448005892189684877714487125553617954968074518855273445496410182178796226000⟩, ⟨27, 46, 668191315233462876182864002107434913110717531688843819426082184557681261564176862590537626128449547655860843631513983782855547183500⟩, ⟨27, 55, 6326312684061071840037012035951080094287817379797751694350895094000086406165493758858311076808028369123573104215513165191225500⟩, ⟨28, 28, 6047058930919755139772036045102426155093087944047410877756214477168429985348689524355147453813213693753256918938560391197556058242000⟩, ⟨28, 36, 13962753886006568760235822775744996629453835250595535177885266137068132215734354317669344175257296340345336043446331844047841220718625⟩, ⟨28, 41, 26216559565711665700014814577983245681798559958048806407325531730169086738988205680824980967472333976366000999661532981273417017394000⟩, ⟨28, 56, 25401493429312234749916461181561616369868828709749437885080664884222523692366069760016602130294243488067402054501753520647780000⟩, ⟨30, 52, 32755837461920924718159099393353216260024958133525832948835301549485638986808393038853887784755682587250944559667811049164745525134000⟩, ⟨30, 56, 33069901710032172696732985714024810820834378990337716524332273775120322296920385498759684833136934089992041040677119825507944000⟩, ⟨36, 41, 6252592162353708169885060734696142157949081443870968493856624113469703399274447260086335177829984414538176106832089790277252149248500⟩, ⟨36, 44, 7064160068809647436008637609863081298696011510182721354819423183971228947090898627121249227007643998277482267040041407265310973328000⟩, ⟨37, 55, 40128832393261352324398903924968735986896089170374152945046227627425881281799465291261596676102892931399438840508183204619418000⟩, ⟨39, 44, 37859350043865663131400684326385638325998825826759954745917754004469151046314925870292266652986664863812938581884722517968676995894000⟩, ⟨41, 44, 146782302487026596806830724316099608313819236226907900162796168107328760653384143812179246282395798136749131811894223080734300200386000⟩, ⟨41, 46, 71305210122087880034266846470933724247815084514400712189473705668048198158539175743340051766584313969823727444877226732257661631962000⟩, ⟨41, 47, 29713394527770320147936849801486266312338974839203798942188641143771210669680785002575285608729561646640725929446143079885903876412800⟩, ⟨41, 52, 10895814606816521866073514234091141127605681228086208382433515239298988560663458552775935025240928328396527026111691773859970071720000⟩, ⟨41, 56, 45994923587574060846325528065212455902808055495788496936723698432131872647012553488664660920651779115903986994383470488821891600⟩, ⟨42, 55, 29228623608463907839660838390093631109200629360946806552776235922538462184244879893457768833144147012706440583525798569508444000⟩, ⟨43, 43, 9437014783865968583056562683792208725449944286411159155875473507023176111190744315259725714989477023765238455080150102715211045530000⟩, ⟨43, 56, 14101796138292551717818406819408661137470183298257989179334041343941079263361462946788848782132542362609605231283943096999756000⟩, ⟨44, 44, 53637763363796130658605252774336306641367340163686747039833918239364568871096322763079540659772293209245744621254447244325607282029000⟩, ⟨44, 46, 11463256550892201069866361963659746931532693518056369661198842765354165097111656794037240383431780512663233151085632224982634824389000⟩, ⟨44, 52, 6045419717330457293434336929882826690155410229776864005737305229546535588497144745411163949488515072529685962874874145496499523664000⟩, ⟨44, 56, 12625744083754910847592771100276730840263510307101357030606440759955784454988926598610884559390649947181705496460281045552856000⟩, ⟨45, 56, 57615205551030932455492336952723848038929752391658952293887508078304724193139403682946747559167397729752880114528977303651101000⟩, ⟨46, 56, 119685799402711387567290552627880553679567544243804351855108604489893085991771882945771346984937076928229019171573422937661872000⟩, ⟨47, 47, 13183811292802708164320344078110622189732467828436046318447950317231692836615562663258963847036668928862898197861972255368579083926500⟩, ⟨55, 56, 33459808862709324454602468276855002161016706673200522209641222946111357951124843297707874696980851957856948056378093752000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 7⟩, 38329982722462460975683898483043786761215776972767543338170887337334916609531346160087545000294942730457896746261921249168568452138000, leaf117_low0, leaf117_high0⟩, ⟨⟨12935, 10⟩, 14500359777133977214225792545083060897258327917845807098286683349673062279561747051899729395099565736386223353085442602559549247592000, leaf117_low1, leaf117_high1⟩, ⟨⟨7136, 4⟩, 38300422151768749018680233618211894895450725280712756176989538082381754876917471705965170156202380069771514830204298958755033370514000, leaf117_low2, leaf117_high2⟩, ⟨⟨12967, 10⟩, 7982579543234509727939604693328019763754763563427523936306246855161252309644197529923482909917602168432154933718131423187610590406000, leaf117_low3, leaf117_high3⟩, ⟨⟨7104, 0⟩, 9586568277933252739137097980085004009163193152735428277904392746151527347456354907216700305056511865265229194889845560712102053072000, leaf117_low4, leaf117_high4⟩, ⟨⟨4805, 1⟩, 48330342703779596384100357433984369928881996224095984997323420145191508724787549769898109851038341068312264903444458050313338121525000, leaf117_low5, leaf117_high5⟩, ⟨⟨2424, 10⟩, 2176185922836851771611950520524760700622883327248912111354890612002065748045078743737488662145114373786300889641433520953999487002000, leaf117_low6, leaf117_high6⟩, ⟨⟨11576, 6⟩, 10006081001988539552889119227538472568190644444385701416531280954682865122920839449848251888757686693540026703627696842577434827170000, leaf117_low7, leaf117_high7⟩, ⟨⟨2424, 7⟩, 19675989322092088646491449864428419378161445103090460295353012944485080627087421447824131678485964940854400336184897941431912357775000, leaf117_low8, leaf117_high8⟩, ⟨⟨3384, 6⟩, 38689315791367604359292773179018575927524706821879946539308126489285430559480188805436569803033283394063445220632998801934770672412500, leaf117_low9, leaf117_high9⟩, ⟨⟨2544, 3⟩, 21827122301545631161183358943712155155471918708363183627746726003937989338458344090496279766437915523633228881729331664666846974594000, leaf117_low10, leaf117_high10⟩, ⟨⟨11576, 1⟩, 13428603544923713355700297416430978569913176780157670520647249129487984215544764092019740364090400182183959968114051315813088509888000, leaf117_low11, leaf117_high11⟩, ⟨⟨4801, 8⟩, 68774585220668953771689694163235261161808835513663402128279880204742063850703515397183363973790289031071380741013518648212511208824000, leaf117_low12, leaf117_high12⟩, ⟨⟨9231, 4⟩, 27555461289825441048779986327435437800638354618179799815277906497278216374752018491542566486404199467745483752527278487730543751396000, leaf117_low13, leaf117_high13⟩, ⟨⟨9246, 0⟩, 10069330565844345744753146529861724607180471526840731134714158836823717620537279648646281293869935029150267074699932600115850976520000, leaf117_low14, leaf117_high14⟩, ⟨⟨9278, 0⟩, 29019186236154669903309126243462739203189797670802934991881262253999639533233677945559906950558339114629416979544139091047053624347600, leaf117_low15, leaf117_high15⟩] }

def tree117 : ProofTree 44 := .leaf leaf117_data

theorem checked117 : CheckTree leSystem115 graph tree117 := by decide +kernel

def tree115 : ProofTree 43 := .split normal115 beta115 tree116 tree117

theorem checked115 : CheckTree leSystem111 graph tree115 := ⟨checked116, checked117⟩

def tree111 : ProofTree 42 := .split normal111 beta111 tree112 tree115

theorem checked111 : CheckTree leSystem95 graph tree111 := ⟨checked112, checked115⟩

def tree95 : ProofTree 41 := .split normal95 beta95 tree96 tree111

theorem checked95 : CheckTree leSystem93 graph tree95 := ⟨checked96, checked111⟩

def tree93 : ProofTree 40 := .split normal93 beta93 tree94 tree95

theorem checked93 : CheckTree leSystem91 graph tree93 := ⟨checked94, checked95⟩

def tree91 : ProofTree 39 := .split normal91 beta91 tree92 tree93

theorem checked91 : CheckTree leSystem83 graph tree91 := ⟨checked92, checked93⟩

def tree83 : ProofTree 38 := .split normal83 beta83 tree84 tree91

theorem checked83 : CheckTree leSystem77 graph tree83 := ⟨checked84, checked91⟩

def tree77 : ProofTree 37 := .split normal77 beta77 tree78 tree83

theorem checked77 : CheckTree leSystem69 graph tree77 := ⟨checked78, checked83⟩

def tree69 : ProofTree 36 := .split normal69 beta69 tree70 tree77

theorem checked69 : CheckTree leSystem67 graph tree69 := ⟨checked70, checked77⟩

def tree67 : ProofTree 35 := .split normal67 beta67 tree68 tree69

theorem checked67 : CheckTree leSystem61 graph tree67 := ⟨checked68, checked69⟩

def tree61 : ProofTree 34 := .split normal61 beta61 tree62 tree67

theorem checked61 : CheckTree leSystem51 graph tree61 := ⟨checked62, checked67⟩

def tree51 : ProofTree 33 := .split normal51 beta51 tree52 tree61

theorem checked51 : CheckTree leSystem1 graph tree51 := ⟨checked52, checked61⟩

def tree1 : ProofTree 32 := .split normal1 beta1 tree2 tree51

theorem checked1 : CheckTree geSystem0 graph tree1 := ⟨checked2, checked51⟩

def normal118 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1]

def beta118 : ℤ := 20

def geSystem118 : LinearSystem 33 := leSystem0.append normal118 beta118

def leSystem118 : LinearSystem 33 := leSystem0.append (fun i => -normal118 i) (-beta118)

def normal119 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]

def beta119 : ℤ := 20

def geSystem119 : LinearSystem 34 := geSystem118.append normal119 beta119

def leSystem119 : LinearSystem 34 := geSystem118.append (fun i => -normal119 i) (-beta119)

def normal120 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta120 : ℤ := 20

def geSystem120 : LinearSystem 35 := geSystem119.append normal120 beta120

def leSystem120 : LinearSystem 35 := geSystem119.append (fun i => -normal120 i) (-beta120)

def normal121 : IVec := tab [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta121 : ℤ := 20

def geSystem121 : LinearSystem 36 := geSystem120.append normal121 beta121

def leSystem121 : LinearSystem 36 := geSystem120.append (fun i => -normal121 i) (-beta121)

def leaf122_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf122_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf122_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf122_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf122_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf122_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf122_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf122_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf122_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf122_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf122_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf122_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf122_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf122_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf122_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf122_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf122_data : Leaf 36 := {
  den := 1043868352587273117289721700
  productCount := 47
  products := tab [⟨5, 42, 48552016399408051966963800⟩, ⟨8, 35, 165437761349736132193181700⟩, ⟨10, 18, 97104032798816103933927600⟩, ⟨10, 33, 48552016399408051966963800⟩, ⟨10, 34, 186116062864397532540027900⟩, ⟨10, 35, 169932057397928181884373300⟩, ⟨10, 41, 124077375242931688360018600⟩, ⟨13, 41, 124077375242931688360018600⟩, ⟨15, 15, 16184005466469350655654600⟩, ⟨15, 19, 105196035532050779261754900⟩, ⟨15, 41, 5394668488823116885218200⟩, ⟨17, 34, 614992207725835324914874800⟩, ⟨17, 41, 16184005466469350655654600⟩, ⟨17, 42, 367738394261709412892927340⟩, ⟨19, 20, 137564046464989480573064100⟩, ⟨19, 23, 97104032798816103933927600⟩, ⟨19, 32, 97104032798816103933927600⟩, ⟨19, 35, 205895560531530010409213400⟩, ⟨20, 20, 275128092929978961146128200⟩, ⟨20, 41, 5394668488823116885218200⟩, ⟨20, 49, 189698967689052644808674325⟩, ⟨21, 35, 43157347910584935081745600⟩, ⟨22, 34, 16184005466469350655654600⟩, ⟨22, 42, 255346258555963731767793462⟩, ⟨23, 49, 174428779124039160790640025⟩, ⟨24, 35, 175326725886751298769591500⟩, ⟨26, 42, 105196035532050779261754900⟩, ⟨28, 35, 43157347910584935081745600⟩, ⟨29, 35, 66535518224401261017050250⟩, ⟨29, 49, 189698967689052644808674325⟩, ⟨31, 49, 174428779124039160790640025⟩, ⟨32, 35, 208564058398461195121139175⟩, ⟨34, 34, 48552016399408051966963800⟩, ⟨34, 49, 254450668585482745593808500⟩, ⟨35, 41, 10789336977646233770436400⟩, ⟨35, 45, 208564058398461195121139175⟩, ⟨35, 46, 43157347910584935081745600⟩, ⟨36, 36, 137564046464989480573064100⟩, ⟨36, 48, 283220095663213636473955500⟩, ⟨37, 42, 48552016399408051966963800⟩, ⟨37, 43, 105196035532050779261754900⟩, ⟨37, 49, 128574028794286079080807185⟩, ⟨41, 41, 10789336977646233770436400⟩, ⟨41, 42, 239164774453539790163847630⟩, ⟨43, 45, 105196035532050779261754900⟩, ⟨45, 49, 210392071064101558523509800⟩, ⟨49, 49, 20681437642500718694999700⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 8
  halves := tab [⟨⟨6592, 5⟩, 302101435374094545572219200, leaf122_low0, leaf122_high0⟩, ⟨⟨2528, 12⟩, 275128092929978961146128200, leaf122_low1, leaf122_high1⟩, ⟨⟨4801, 8⟩, 5394668488823116885218200, leaf122_low2, leaf122_high2⟩, ⟨⟨2544, 3⟩, 97104032798816103933927600, leaf122_low3, leaf122_high3⟩, ⟨⟨2424, 7⟩, 84966028698964090942186650, leaf122_low4, leaf122_high4⟩, ⟨⟨4743, 6⟩, 64736021865877402622618400, leaf122_low5, leaf122_high5⟩, ⟨⟨11576, 6⟩, 141610047831606818236977750, leaf122_low6, leaf122_high6⟩, ⟨⟨13831, 3⟩, 72828024599112077950445700, leaf122_low7, leaf122_high7⟩] }

def tree122 : ProofTree 36 := .leaf leaf122_data

theorem checked122 : CheckTree geSystem121 graph tree122 := by decide +kernel

def leaf123_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf123_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf123_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf123_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf123_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf123_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf123_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf123_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf123_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf123_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf123_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf123_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf123_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf123_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf123_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf123_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf123_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf123_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf123_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf123_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf123_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf123_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf123_low11 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf123_high11 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf123_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf123_high12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf123_low13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf123_high13 : Dual 36 := { den := 2, massCoeff := 4, terms := 5, row := tab [1, 3, 8, 27, 28], coeff := tab [1, 1, 3, 1, 1] }

def leaf123_low14 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf123_high14 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf123_data : Leaf 36 := {
  den := 86325
  productCount := 78
  products := tab [⟨1, 25, 12156⟩, ⟨1, 39, 1000⟩, ⟨5, 46, 350⟩, ⟨6, 28, 1312⟩, ⟨7, 28, 10498⟩, ⟨10, 15, 3240⟩, ⟨10, 17, 10182⟩, ⟨10, 41, 30354⟩, ⟨10, 43, 39604⟩, ⟨10, 47, 8150⟩, ⟨11, 42, 990⟩, ⟨11, 43, 9424⟩, ⟨11, 49, 2664⟩, ⟨12, 41, 27190⟩, ⟨12, 48, 778⟩, ⟨14, 15, 7520⟩, ⟨14, 19, 10864⟩, ⟨14, 22, 5818⟩, ⟨14, 35, 9260⟩, ⟨14, 38, 3652⟩, ⟨14, 45, 880⟩, ⟨14, 46, 15844⟩, ⟨15, 21, 2272⟩, ⟨15, 22, 9382⟩, ⟨15, 38, 8190⟩, ⟨15, 43, 880⟩, ⟨15, 44, 5676⟩, ⟨16, 22, 12308⟩, ⟨16, 25, 18624⟩, ⟨16, 28, 1556⟩, ⟨17, 17, 10862⟩, ⟨17, 21, 18324⟩, ⟨17, 25, 1678⟩, ⟨17, 36, 26680⟩, ⟨17, 39, 1556⟩, ⟨17, 40, 3216⟩, ⟨17, 41, 432⟩, ⟨19, 19, 7338⟩, ⟨19, 36, 2360⟩, ⟨19, 38, 23686⟩, ⟨19, 42, 6830⟩, ⟨20, 28, 2230⟩, ⟨20, 38, 5608⟩, ⟨20, 43, 4414⟩, ⟨20, 45, 4414⟩, ⟨21, 21, 4882⟩, ⟨21, 28, 4882⟩, ⟨21, 30, 3642⟩, ⟨21, 36, 7066⟩, ⟨21, 41, 15284⟩, ⟨21, 47, 8514⟩, ⟨21, 48, 20436⟩, ⟨22, 22, 25894⟩, ⟨22, 25, 24904⟩, ⟨22, 33, 5818⟩, ⟨22, 36, 29418⟩, ⟨22, 38, 11968⟩, ⟨22, 39, 17420⟩, ⟨22, 43, 5818⟩, ⟨22, 45, 11636⟩, ⟨25, 42, 10064⟩, ⟨25, 46, 624⟩, ⟨25, 48, 17750⟩, ⟨27, 48, 874⟩, ⟨28, 33, 4912⟩, ⟨28, 36, 12938⟩, ⟨28, 40, 1270⟩, ⟨28, 41, 14014⟩, ⟨28, 42, 1660⟩, ⟨28, 43, 2930⟩, ⟨28, 45, 7842⟩, ⟨36, 36, 14646⟩, ⟨36, 41, 1826⟩, ⟨36, 48, 7276⟩, ⟨38, 38, 2550⟩, ⟨38, 42, 11842⟩, ⟨39, 44, 874⟩, ⟨39, 48, 778⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨6624, 4⟩, 6992, leaf123_low0, leaf123_high0⟩, ⟨⟨6624, 9⟩, 14049, leaf123_low1, leaf123_high1⟩, ⟨⟨7104, 0⟩, 1310, leaf123_low2, leaf123_high2⟩, ⟨⟨13831, 3⟩, 6209, leaf123_low3, leaf123_high3⟩, ⟨⟨13831, 7⟩, 8044, leaf123_low4, leaf123_high4⟩, ⟨⟨3448, 7⟩, 11196, leaf123_low5, leaf123_high5⟩, ⟨⟨5056, 0⟩, 199, leaf123_low6, leaf123_high6⟩, ⟨⟨4801, 8⟩, 7407, leaf123_low7, leaf123_high7⟩, ⟨⟨9743, 12⟩, 48, leaf123_low8, leaf123_high8⟩, ⟨⟨9743, 4⟩, 5941, leaf123_low9, leaf123_high9⟩, ⟨⟨4743, 6⟩, 7812, leaf123_low10, leaf123_high10⟩, ⟨⟨3448, 13⟩, 3716, leaf123_low11, leaf123_high11⟩, ⟨⟨11326, 0⟩, 4272, leaf123_low12, leaf123_high12⟩, ⟨⟨11294, 8⟩, 5540, leaf123_low13, leaf123_high13⟩, ⟨⟨10552, 6⟩, 3590, leaf123_low14, leaf123_high14⟩] }

def tree123 : ProofTree 36 := .leaf leaf123_data

theorem checked123 : CheckTree leSystem121 graph tree123 := by decide +kernel

def tree121 : ProofTree 35 := .split normal121 beta121 tree122 tree123

theorem checked121 : CheckTree geSystem120 graph tree121 := ⟨checked122, checked123⟩

def leaf124_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf124_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf124_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf124_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_low5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_high5 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf124_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf124_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf124_low7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf124_high7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf124_low8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf124_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf124_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf124_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf124_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf124_high10 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf124_low11 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf124_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf124_low12 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf124_high12 : Dual 35 := { den := 1, massCoeff := 1, terms := 5, row := tab [28, 29, 31, 33, 34], coeff := tab [1, 1, 1, 1, 1] }

def leaf124_low13 : Dual 35 := { den := 1, massCoeff := 0, terms := 5, row := tab [28, 29, 31, 33, 34], coeff := tab [1, 1, 1, 1, 1] }

def leaf124_high13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf124_low14 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf124_high14 : Dual 35 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf124_low15 : Dual 35 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf124_high15 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf124_low16 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf124_high16 : Dual 35 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 34], coeff := tab [1, 1, 1] }

def leaf124_data : Leaf 35 := {
  den := 3009387
  productCount := 81
  products := tab [⟨1, 21, 26296⟩, ⟨1, 25, 505408⟩, ⟨5, 14, 175070⟩, ⟨5, 20, 219598⟩, ⟨5, 46, 612238⟩, ⟨5, 47, 263640⟩, ⟨10, 41, 989508⟩, ⟨10, 43, 1743520⟩, ⟨11, 15, 320234⟩, ⟨11, 23, 912⟩, ⟨11, 32, 12948⟩, ⟨11, 41, 72750⟩, ⟨11, 42, 188018⟩, ⟨11, 46, 257984⟩, ⟨12, 22, 214768⟩, ⟨12, 41, 451530⟩, ⟨12, 48, 261974⟩, ⟨14, 15, 354008⟩, ⟨14, 19, 78434⟩, ⟨14, 22, 793580⟩, ⟨14, 27, 360762⟩, ⟨14, 35, 17720⟩, ⟨14, 46, 366290⟩, ⟨15, 22, 808164⟩, ⟨15, 27, 2898⟩, ⟨15, 38, 12036⟩, ⟨15, 43, 72924⟩, ⟨15, 45, 60888⟩, ⟨15, 46, 270428⟩, ⟨15, 47, 472286⟩, ⟨16, 22, 129964⟩, ⟨16, 28, 5684⟩, ⟨17, 17, 264406⟩, ⟨17, 21, 511092⟩, ⟨17, 36, 293954⟩, ⟨17, 41, 89110⟩, ⟨17, 47, 257956⟩, ⟨19, 19, 27768⟩, ⟨19, 20, 17720⟩, ⟨19, 27, 280940⟩, ⟨19, 38, 777630⟩, ⟨20, 38, 487020⟩, ⟨21, 22, 26296⟩, ⟨21, 27, 52592⟩, ⟨21, 36, 71344⟩, ⟨21, 38, 75356⟩, ⟨21, 41, 528306⟩, ⟨21, 47, 505408⟩, ⟨22, 22, 1543332⟩, ⟨22, 25, 1937312⟩, ⟨22, 33, 79128⟩, ⟨22, 36, 1175714⟩, ⟨22, 38, 652586⟩, ⟨22, 39, 61466⟩, ⟨22, 43, 360068⟩, ⟨22, 45, 439196⟩, ⟨23, 38, 12036⟩, ⟨25, 25, 941440⟩, ⟨25, 42, 17720⟩, ⟨25, 45, 12036⟩, ⟨25, 46, 636718⟩, ⟨26, 47, 97122⟩, ⟨27, 36, 517444⟩, ⟨28, 28, 26296⟩, ⟨28, 36, 45048⟩, ⟨28, 37, 29548⟩, ⟨28, 38, 49060⟩, ⟨28, 41, 528306⟩, ⟨33, 43, 12036⟩, ⟨36, 36, 818710⟩, ⟨36, 38, 1102256⟩, ⟨36, 47, 443576⟩, ⟨38, 38, 299594⟩, ⟨38, 42, 12036⟩, ⟨38, 47, 451600⟩, ⟨39, 47, 4018⟩, ⟨41, 47, 641702⟩, ⟨43, 47, 97122⟩, ⟨44, 48, 469376⟩, ⟨45, 46, 12036⟩, ⟨47, 47, 273466⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 17
  halves := tab [⟨⟨6640, 3⟩, 162907, leaf124_low0, leaf124_high0⟩, ⟨⟨6624, 9⟩, 226072, leaf124_low1, leaf124_high1⟩, ⟨⟨9735, 3⟩, 327443, leaf124_low2, leaf124_high2⟩, ⟨⟨9231, 9⟩, 134724, leaf124_low3, leaf124_high3⟩, ⟨⟨13831, 3⟩, 132203, leaf124_low4, leaf124_high4⟩, ⟨⟨9247, 9⟩, 29078, leaf124_low5, leaf124_high5⟩, ⟨⟨9247, 5⟩, 6018, leaf124_low6, leaf124_high6⟩, ⟨⟨9278, 0⟩, 109799, leaf124_low7, leaf124_high7⟩, ⟨⟨13831, 7⟩, 254330, leaf124_low8, leaf124_high8⟩, ⟨⟨11326, 8⟩, 136947, leaf124_low9, leaf124_high9⟩, ⟨⟨4801, 8⟩, 634719, leaf124_low10, leaf124_high10⟩, ⟨⟨5056, 0⟩, 7866, leaf124_low11, leaf124_high11⟩, ⟨⟨3448, 7⟩, 389106, leaf124_low12, leaf124_high12⟩, ⟨⟨12807, 7⟩, 13148, leaf124_low13, leaf124_high13⟩, ⟨⟨3448, 13⟩, 187475, leaf124_low14, leaf124_high14⟩, ⟨⟨4743, 6⟩, 2842, leaf124_low15, leaf124_high15⟩, ⟨⟨11576, 6⟩, 254710, leaf124_low16, leaf124_high16⟩] }

def tree124 : ProofTree 35 := .leaf leaf124_data

theorem checked124 : CheckTree leSystem120 graph tree124 := by decide +kernel

def tree120 : ProofTree 34 := .split normal120 beta120 tree121 tree124

theorem checked120 : CheckTree geSystem119 graph tree120 := ⟨checked121, checked124⟩

def normal125 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta125 : ℤ := 20

def geSystem125 : LinearSystem 35 := leSystem119.append normal125 beta125

def leSystem125 : LinearSystem 35 := leSystem119.append (fun i => -normal125 i) (-beta125)

def leaf126_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf126_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf126_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf126_high1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf126_low2 : Dual 35 := { den := 1, massCoeff := 1, terms := 6, row := tab [7, 8, 11, 13, 33, 34], coeff := tab [1, 2, 1, 1, 1, 2] }

def leaf126_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf126_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf126_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf126_low4 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf126_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf126_low5 : Dual 35 := { den := 2, massCoeff := 1, terms := 7, row := tab [8, 11, 13, 22, 24, 32, 33], coeff := tab [1, 3, 1, 1, 1, 1, 1] }

def leaf126_high5 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf126_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf126_high6 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf126_data : Leaf 35 := {
  den := 48
  productCount := 34
  products := tab [⟨0, 44, 6⟩, ⟨3, 48, 12⟩, ⟨6, 46, 6⟩, ⟨8, 48, 2⟩, ⟨10, 43, 6⟩, ⟨12, 36, 4⟩, ⟨15, 15, 6⟩, ⟨15, 27, 12⟩, ⟨15, 41, 12⟩, ⟨15, 46, 6⟩, ⟨15, 48, 4⟩, ⟨17, 46, 6⟩, ⟨19, 19, 6⟩, ⟨19, 21, 12⟩, ⟨19, 46, 12⟩, ⟨19, 48, 10⟩, ⟨21, 21, 6⟩, ⟨21, 47, 12⟩, ⟨21, 48, 6⟩, ⟨22, 22, 12⟩, ⟨22, 25, 24⟩, ⟨22, 41, 6⟩, ⟨22, 46, 30⟩, ⟨24, 48, 4⟩, ⟨25, 25, 12⟩, ⟨25, 47, 12⟩, ⟨25, 48, 10⟩, ⟨27, 27, 6⟩, ⟨27, 41, 6⟩, ⟨37, 46, 6⟩, ⟨41, 47, 6⟩, ⟨45, 46, 6⟩, ⟨46, 47, 12⟩, ⟨47, 47, 6⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 7
  halves := tab [⟨⟨12807, 7⟩, 9, leaf126_low0, leaf126_high0⟩, ⟨⟨4801, 1⟩, 12, leaf126_low1, leaf126_high1⟩, ⟨⟨12933, 1⟩, 3, leaf126_low2, leaf126_high2⟩, ⟨⟨4801, 8⟩, 9, leaf126_low3, leaf126_high3⟩, ⟨⟨5056, 0⟩, 3, leaf126_low4, leaf126_high4⟩, ⟨⟨9735, 3⟩, 6, leaf126_low5, leaf126_high5⟩, ⟨⟨8207, 9⟩, 6, leaf126_low6, leaf126_high6⟩] }

def tree126 : ProofTree 35 := .leaf leaf126_data

theorem checked126 : CheckTree geSystem125 graph tree126 := by decide +kernel

def normal127 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta127 : ℤ := 20

def geSystem127 : LinearSystem 36 := leSystem125.append normal127 beta127

def leSystem127 : LinearSystem 36 := leSystem125.append (fun i => -normal127 i) (-beta127)

def leaf128_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf128_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf128_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf128_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf128_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf128_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf128_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf128_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf128_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf128_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf128_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf128_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf128_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_high8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_low9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf128_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf128_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf128_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf128_high11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf128_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf128_high12 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_low13 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_high13 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf128_low14 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf128_high14 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_low15 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf128_high15 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf128_low16 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf128_high16 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf128_low17 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf128_high17 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf128_data : Leaf 36 := {
  den := 59964220758496880696127401997679316504746842929323108759016234148775930213346593760208343708358320670351114251574320028250
  productCount := 80
  products := tab [⟨1, 25, 12207608201281693738830449795270461533366862683781663810011092068316046399727897827779093791822904712084573658711726500000⟩, ⟨2, 17, 4107107635938060249666792424271815551499865034433940591422909879422494514757769460962391007221514242860234644629589080000⟩, ⟨4, 27, 1087425907753548594600896854302019557935974628287950073687620180510308133181979375415430986886110765855740882593637316000⟩, ⟨4, 36, 2565803217253222425386132446351742774011484622145577466147244175068696256287658829653525412118416663289230581478580056000⟩, ⟨5, 20, 10261180147113699190611365885667338105137630717045652643383868960781761696763796214768069938897815263445463240486331648000⟩, ⟨5, 35, 1087425907753548594600896854302019557935974628287950073687620180510308133181979375415430986886110765855740882593637316000⟩, ⟨5, 37, 12268162015657988737418051358346792674501058228117081833419414312062014930512351867943609714264180748819256220325712016000⟩, ⟨5, 41, 3659370243171442308440981211306815964332195975201613642066681423773939634230778227076615787848960817771726401816987552000⟩, ⟨5, 42, 562160357669021996673142213072204753611544026588145618451010789745953936707469694969227269113444761991494616983675005325⟩, ⟨5, 46, 8432405365035329950097133196083071304173160398822184276765161846189309050612045424538409036701671429872419254755125079875⟩, ⟨5, 49, 2922211085998814797521207085495541279332262646332140966606943676392223192761375932263689508062091030495098723761793400000⟩, ⟨7, 49, 28621882677746494511028436525353215221679162535841805783402666188577503526659350517745949206820610287511973351306284807200⟩, ⟨10, 43, 7143019800684751807257480993686530620602273106908934922010753608475234974255832278814841789362056745889837557493717936000⟩, ⟨12, 30, 558173404777752337122268864043323868834157189520144585696039082017259227936494732593558990609094089920632953033436175500⟩, ⟨12, 36, 12535980101330107242885401267115367327922932997087567798210693569247753292431379957501932133540231626291169159217839840000⟩, ⟨12, 41, 2612529463026160316489291612617715037530827011529971338859469230354640701711062482844541665589452835811095315442805004000⟩, ⟨14, 17, 3232719181521648691228217377497667927745031188836693619845136042513730883391791903417120871011775375511343251999145908000⟩, ⟨14, 41, 4220913523503718232003928124966721725440866881198143637978539114070179278965582514182354467533350615176361816905358699200⟩, ⟨15, 15, 9814698023279786130257550147508746669929498102465681350534837106476445412172266124425372949544147713095152655260574084000⟩, ⟨15, 21, 989501179615440258170547349742054571813498836678804168890668056758554784083555018647704764116074388543884914382706280000⟩, ⟨15, 27, 14244001337616007331694912776182553818817029024404153175120242490279867998458869057543958614848194819096966733923939880000⟩, ⟨15, 38, 687801341326019266002593183877011029792365301908332491118372603373568945849945542680458806840224387281912079173630872000⟩, ⟨15, 46, 6670361602005544896793715251285488617592364811428286364934357458862767452936836241581561107441105866503945397349747456000⟩, ⟨16, 45, 59963771484695679645135169394368507051898029502735532634774484239568419915463434130050908705434107945759425811592000568⟩, ⟨17, 17, 4287439854394152321051960752266026183972568071192570812758296456202777254781373437294677258898108423110694091261865096000⟩, ⟨17, 21, 3284803808506422837703430332022334972767776052244373968177764442769054152189726252022122818450203550197347708261215928000⟩, ⟨17, 42, 5401436334783292291794160167377842019035201090977482704699007065966345919278037800226517885998633744461358199738705012000⟩, ⟨17, 45, 10945234884664496956502836070864576315184074814049150973648646059406105762844949342887231936154266064007599560234598088000⟩, ⟨17, 47, 3699892283098244063210467898801461073414984799104958396613744772228689739464765084620162452037423681759624145821634077600⟩, ⟨17, 48, 1268116013271509841437903884473049998076393373169633620674989092679694680991673833566031301927609533596120787556326296000⟩, ⟨19, 38, 3754440075070391391019196652599101514877336373158754279458151964910366184331342029609627557585319817713023083015599320000⟩, ⟨19, 49, 7198092609556551574899237017838742453839234467266320295934271760192343387614125358439478359350177759511304420923556528000⟩, ⟨20, 20, 1115299907264580474800107089391974420002479760991798747036286905987596431688050744213200708963216449757013390368779004000⟩, ⟨20, 47, 6311975945757439962645807304670369163357687316077424487870998341007202096364572013689569337414116625869413243325473744000⟩, ⟨20, 49, 7288414213609419625375545451249210801888158282100451480469826813649200210719312435696795533257184391197278275442121616000⟩, ⟨21, 27, 2861907275405930164881451266549406018386042317176014057568782202343038223238027538025157006395718788320336231916890936200⟩, ⟨21, 38, 6434791515456729773239741055291903469012642316920912110571318473821611099418835502163481948342575263047296873649613268500⟩, ⟨21, 41, 4302743908062132737895195361122625696853751735310793944785344670625520207674475426125790395657103928932355745259273323200⟩, ⟨22, 27, 5339239926719478324566830151553360216949824544764122768849782843249242869185100299251108309387968515718305038018465804000⟩, ⟨22, 33, 16146400930313451275817177744829958355315885822057916194949285545989894852111775556540234676438213250659945488807055208000⟩, ⟨22, 46, 16797266574497656913982251364848850585083691065647852602120143885852327720912517078654837454045393780892444717562331776000⟩, ⟨25, 25, 8397081105576773810270275067793076391468664813668530602356211437497911586007446790204615581730449586659309180079310672000⟩, ⟨25, 34, 16062939920985448803918161154450587587114568629563661409542313598794718615266027757879698586245686123949176494365167008000⟩, ⟨25, 41, 15879160768014938140610159730794078650986298018257656163259506709148106362136024273858704965526081789747659314073335096000⟩, ⟨25, 42, 2612529463026160316489291612617715037530827011529971338859469230354640701711062482844541665589452835811095315442805004000⟩, ⟨25, 44, 2551649850412582112558943378483766257527575723520660963181892946364613613423975920427698242784430125351464928152851088000⟩, ⟨25, 46, 10619701926627678506025727674494601427795894312649047819038772700746464349965796026610089377169904627245408149101266648000⟩, ⟨27, 27, 8860888525127004890236534585664645628051173786391492720552662639222849312348736763166758483860326779245978846044168236800⟩, ⟨27, 38, 5898075883740558653619852727314935119858822574039560587026998449793615073652141061972220528403354879910763194582819728000⟩, ⟨27, 42, 2612529463026160316489291612617715037530827011529971338859469230354640701711062482844541665589452835811095315442805004000⟩, ⟨27, 45, 59963771484695679645135169394368507051898029502735532634774484239568419915463434130050908705434107945759425811592000568⟩, ⟨28, 43, 469383729821492599961919134202493205885698861078164639019761129076856515972316509824273257968173056326883959386238752000⟩, ⟨28, 45, 5669750232879755937669512419611410738720060343526895172044452774964331585018125323704710792291816989732648689276941472000⟩, ⟨28, 49, 2228618684680907954290738003042731969408521421704456497459678856755156140876689770222565712629374511340652294972060416000⟩, ⟨32, 46, 59963771484695679645135169394368507051898029502735532634774484239568419915463434130050908705434107945759425811592000568⟩, ⟨32, 49, 755845859050785877879855076399603030065941548353809234892115347557585124984833203319969437463455142173438140482252108000⟩, ⟨33, 41, 5847530907195500674614245242358631006834027699734848040625171335418906197429944817646808473047652370597107127016950410000⟩, ⟨34, 46, 13561786045727319027246595106434256665895801804371220869730943190084946897716375061867497607821304332560194681526385524000⟩, ⟨34, 49, 4568668303595861306296012906237600537287468914494135819792341656348070088797214028956259710890217748248337204692723852800⟩, ⟨36, 36, 5258205931204342903114719744531471107417702418452356993268588837196556215183977360476639549211759887317858587188505952000⟩, ⟨36, 38, 3394175744416736583686896380813311719918756386947294300081574579598212448045100045097221247477402336552420328958037768000⟩, ⟨36, 41, 5898075883740558653619852727314935119858822574039560587026998449793615073652141061972220528403354879910763194582819728000⟩, ⟨38, 42, 3728940654013171652957252259228533036326657802577335028441342049000242763047876545700257111070125067840606218975630928000⟩, ⟨38, 46, 3081649926408343279407374872515726272474416933759427801358860003746556912143731090195335779294258224193203896098946496000⟩, ⟨38, 48, 97502067454789723000219787633119523661622812199569971763860949983038081163355177447237249927535134871153537905027643200⟩, ⟨41, 41, 10841934440162148137857773052113093699282573011100667011742053210992673903907024958867790563911823557869633555833301112800⟩, ⟨41, 43, 10338581290464772352609511964546294319292763707368195281857669696477313778528178298284639431971397921682659622688275960000⟩, ⟨41, 47, 2612529463026160316489291612617715037530827011529971338859469230354640701711062482844541665589452835811095315442805004000⟩, ⟨41, 49, 7164670220453412745543599357131220971755308153717593242691030947892459214872380181308558521316669517738747325174071112000⟩, ⟨42, 46, 403343754381361073846200690993510137120390332978041699337048100266155290911189018812001628063458125195691205010708524000⟩, ⟨42, 49, 3913891488533092390630743815149668563732260546360816785274689242237840216157096070064899213532029213208435428589133042000⟩, ⟨43, 43, 8093269770940521179097998323166301565286850607731176183834592964849725387363162888718527555334664876114769127944932592000⟩, ⟨44, 47, 2753438486542148555133757778312839609525929926146019355678420194674060098159035240665602950759729446488953226042489822000⟩, ⟨45, 45, 2872515999266858905156175779370946445599905604921462641186801640218846463016212413415612393074687805784882673609197632000⟩, ⟨45, 48, 4709543999351098733190925914823190266244203644573255328616137589612121475661398034550458537705554938217831009538752257000⟩, ⟨46, 46, 3987160815801146886443146856731152359383050201616052365545630633921759342488442165101168636215305743459883593730367704000⟩, ⟨46, 47, 8878131214967078782410789643340968277101407280744824006604960045178819453503081266827925803474467438571177122590077754000⟩, ⟨47, 48, 4565143096571481783683130180229701154156845867492211332277069787786073121136105067514163831483666654306787561787868356000⟩, ⟨47, 49, 12560717159817856391968204882244769236736381407676841990890830031967883953148078187533432606784922429439588284759708680000⟩, ⟨49, 49, 1287101155605841608544568029929627045305892047407202089382785646556392851720806035619779606050984640249886665147808093000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 18
  halves := tab [⟨⟨13831, 7⟩, 3561384218013693680581232436405864369104440978753629700684119920305859193874209485624570544659760554789579157318309426000, leaf128_low0, leaf128_high0⟩, ⟨⟨12807, 7⟩, 5372248301659164974794718733619312884755027676134408720902061829104944076747712148673862703517153281043005211051720736000, leaf128_low1, leaf128_high1⟩, ⟨⟨4743, 13⟩, 2646957654672474823045015966474670939472578551903436075558805755906246040410949554127883915689790843106528134297779312000, leaf128_low2, leaf128_high2⟩, ⟨⟨4803, 2⟩, 13172369473687247659751004424336688434351370415355018644360296537872406997823115038404625846767492565134037801234964059200, leaf128_low3, leaf128_high3⟩, ⟨⟨6624, 9⟩, 3361197953178008948718339091612584476003252774817014161142067502217960757593241823433346900528817709964093375089237700000, leaf128_low4, leaf128_high4⟩, ⟨⟨7104, 5⟩, 5482798550105276263849164794161009325347157790180679488596278072830908765418531592909747439501498295966428980458064866750, leaf128_low5, leaf128_high5⟩, ⟨⟨7104, 0⟩, 2242412507045406302518905226659210097508652072816979752269959936936769165813729531179189106712909853927291546970891988000, leaf128_low6, leaf128_high6⟩, ⟨⟨6640, 9⟩, 4974267407253164334198712915669205698623359265567833957202883351691471197532762149424677653973511227318679641188881865300, leaf128_low7, leaf128_high7⟩, ⟨⟨11326, 0⟩, 1560395540493939619018387307660147023655339057692002707968109255304754421591985274759689074119103180744669073164104104000, leaf128_low8, leaf128_high8⟩, ⟨⟨11326, 8⟩, 3868630418367463202911946412539903680767614806628098879662869950939898059062157040648445722931232770694156503973677456000, leaf128_low9, leaf128_high9⟩, ⟨⟨6640, 3⟩, 4198540552788386905135137533896538195734332406834265301178105718748955793003723395102307790865224793329654590039655336000, leaf128_low10, leaf128_high10⟩, ⟨⟨4803, 11⟩, 132663211249326724878617631403470148344907144917556488130032044777806238751025296747900240498748026428671296043345134000, leaf128_low11, leaf128_high11⟩, ⟨⟨4803, 8⟩, 1625266274192892886244747815253925298125624194795970214066640799645934348635956131912934758064547861582637789472536392000, leaf128_low12, leaf128_high12⟩, ⟨⟨11576, 2⟩, 1173989501959403366546321087540347276618485517372834223271187191437333522441302174232924417425667776046494782455867481000, leaf128_low13, leaf128_high13⟩, ⟨⟨4801, 8⟩, 3313362036216338093599113133651090012301643139639025388174870422941112151663073853547287408251749899967838892554274964000, leaf128_low14, leaf128_high14⟩, ⟨⟨3448, 13⟩, 1023272550933373372783876610825401144230341800387978372607073109890246073642720718942848271423790237982242761289965880000, leaf128_low15, leaf128_high15⟩, ⟨⟨5056, 0⟩, 764681464204408242020852319588121237643758080800028046352065686370691858645654845441669399006598613548473017788633376000, leaf128_low16, leaf128_high16⟩, ⟨⟨10552, 6⟩, 1489783142476911295531308556381826262158957254726348636888807061852631550694743705094432514420723178776631697182409952000, leaf128_low17, leaf128_high17⟩] }

def tree128 : ProofTree 36 := .leaf leaf128_data

theorem checked128 : CheckTree geSystem127 graph tree128 := by decide +kernel

def leaf129_low0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf129_high0 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf129_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf129_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_low2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf129_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf129_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf129_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf129_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf129_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf129_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf129_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf129_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf129_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf129_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf129_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf129_high9 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf129_low10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf129_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf129_data : Leaf 36 := {
  den := 706
  productCount := 62
  products := tab [⟨1, 16, 42⟩, ⟨1, 25, 220⟩, ⟨1, 37, 78⟩, ⟨1, 42, 34⟩, ⟨1, 47, 58⟩, ⟨4, 14, 70⟩, ⟨4, 36, 62⟩, ⟨4, 38, 62⟩, ⟨10, 17, 118⟩, ⟨10, 27, 62⟩, ⟨10, 28, 42⟩, ⟨10, 33, 80⟩, ⟨10, 42, 8⟩, ⟨10, 43, 58⟩, ⟨11, 27, 22⟩, ⟨11, 47, 102⟩, ⟨12, 22, 58⟩, ⟨12, 33, 14⟩, ⟨12, 49, 194⟩, ⟨13, 43, 52⟩, ⟨14, 14, 68⟩, ⟨14, 17, 2⟩, ⟨14, 22, 22⟩, ⟨14, 36, 22⟩, ⟨14, 38, 22⟩, ⟨14, 45, 34⟩, ⟨14, 46, 22⟩, ⟨14, 47, 70⟩, ⟨14, 49, 34⟩, ⟨15, 15, 158⟩, ⟨15, 25, 24⟩, ⟨15, 43, 34⟩, ⟨16, 22, 68⟩, ⟨17, 17, 108⟩, ⟨17, 19, 144⟩, ⟨17, 36, 238⟩, ⟨17, 42, 110⟩, ⟨19, 20, 234⟩, ⟨19, 28, 46⟩, ⟨19, 38, 4⟩, ⟨19, 46, 4⟩, ⟨20, 43, 14⟩, ⟨21, 22, 68⟩, ⟨21, 27, 128⟩, ⟨22, 22, 66⟩, ⟨22, 39, 54⟩, ⟨22, 43, 34⟩, ⟨22, 45, 34⟩, ⟨22, 47, 6⟩, ⟨22, 48, 60⟩, ⟨25, 25, 96⟩, ⟨25, 33, 8⟩, ⟨25, 34, 4⟩, ⟨25, 41, 94⟩, ⟨25, 42, 108⟩, ⟨25, 45, 22⟩, ⟨28, 28, 172⟩, ⟨28, 35, 12⟩, ⟨28, 44, 128⟩, ⟨28, 48, 82⟩, ⟨38, 45, 66⟩, ⟨45, 46, 66⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨6624, 9⟩, 114, leaf129_low0, leaf129_high0⟩, ⟨⟨4803, 2⟩, 23, leaf129_low1, leaf129_high1⟩, ⟨⟨12807, 7⟩, 119, leaf129_low2, leaf129_high2⟩, ⟨⟨6851, 2⟩, 17, leaf129_low3, leaf129_high3⟩, ⟨⟨4803, 8⟩, 45, leaf129_low4, leaf129_high4⟩, ⟨⟨3448, 7⟩, 20, leaf129_low5, leaf129_high5⟩, ⟨⟨9247, 9⟩, 81, leaf129_low6, leaf129_high6⟩, ⟨⟨2424, 7⟩, 75, leaf129_low7, leaf129_high7⟩, ⟨⟨9735, 3⟩, 60, leaf129_low8, leaf129_high8⟩, ⟨⟨11576, 2⟩, 119, leaf129_low9, leaf129_high9⟩, ⟨⟨9278, 8⟩, 33, leaf129_low10, leaf129_high10⟩] }

def tree129 : ProofTree 36 := .leaf leaf129_data

theorem checked129 : CheckTree leSystem127 graph tree129 := by decide +kernel

def tree127 : ProofTree 35 := .split normal127 beta127 tree128 tree129

theorem checked127 : CheckTree leSystem125 graph tree127 := ⟨checked128, checked129⟩

def tree125 : ProofTree 34 := .split normal125 beta125 tree126 tree127

theorem checked125 : CheckTree leSystem119 graph tree125 := ⟨checked126, checked127⟩

def tree119 : ProofTree 33 := .split normal119 beta119 tree120 tree125

theorem checked119 : CheckTree geSystem118 graph tree119 := ⟨checked120, checked125⟩

def normal130 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0]

def beta130 : ℤ := 20

def geSystem130 : LinearSystem 34 := leSystem118.append normal130 beta130

def leSystem130 : LinearSystem 34 := leSystem118.append (fun i => -normal130 i) (-beta130)

def normal131 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1]

def beta131 : ℤ := 20

def geSystem131 : LinearSystem 35 := geSystem130.append normal131 beta131

def leSystem131 : LinearSystem 35 := geSystem130.append (fun i => -normal131 i) (-beta131)

def leaf132_low0 : Dual 35 := { den := 3, massCoeff := 1, terms := 9, row := tab [3, 7, 8, 21, 27, 28, 29, 33, 34], coeff := tab [2, 1, 3, 1, 3, 1, 2, 1, 1] }

def leaf132_high0 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf132_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf132_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf132_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf132_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf132_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf132_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf132_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf132_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf132_low5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf132_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf132_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf132_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf132_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf132_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf132_low8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf132_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf132_low9 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf132_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf132_data : Leaf 35 := {
  den := 61777134470802053368164411907766889336719146749238049199919527642240255121367339999829757252401935621740800
  productCount := 73
  products := tab [⟨1, 37, 9763912308545786924008024531520181167941592113025348966422979594946491074626601931355231796989428728128000⟩, ⟨1, 45, 8339383743618097787454738105207024475903965694450295563161221528845584548259290559122348341141416758016000⟩, ⟨2, 45, 2490461332522714769200987680738138328485023526479616173662869657963138852244346393768664999384897666816000⟩, ⟨4, 21, 7985843117003222717582218559732747218757972797070037525968154338871097475465628080669183316794567864006400⟩, ⟨4, 36, 7985843117003222717582218559732747218757972797070037525968154338871097475465628080669183316794567864006400⟩, ⟨5, 36, 7771345347906933776664104649373383079424670679518643055705700007091540897438159281723195758652086681744000⟩, ⟨6, 46, 2436690737885236717661780999051667824486410296177304275095129174886466287440153557862986810754197697856000⟩, ⟨9, 38, 18585096760959775336716632950651223034236487191278581069630659487228471340555650700501390950358437784665600⟩, ⟨10, 38, 4193027846800121208326700601242755519112228524031480473380359360032207758397815478196489148662733062720000⟩, ⟨12, 22, 8646178717429509195318113184229274575058271225016765753905611384066413590696236175873686420436950491368000⟩, ⟨12, 35, 6675566556096065987224890004835688548681849539053293515556349901765562510592077658144569231918605177632000⟩, ⟨12, 41, 8646178717429509195318113184229274575058271225016765753905611384066413590696236175873686420436950491368000⟩, ⟨12, 46, 9927127320854345473030581645958332596958741285160645570681312271423595294500967341457365738861171890560000⟩, ⟨14, 15, 5219517724049549788288646977940435558763746763794378425333583946531895777940012928596503978499292850752000⟩, ⟨14, 19, 6006124147222025471556857250113465544506127339515463233629088824046134631705019022935156215723377822248000⟩, ⟨15, 15, 353518036868984944984339850405207046151188365783865401856770402886835637427150108032970568184821747968000⟩, ⟨15, 17, 4442041218261220284080856189545587604534872188707650951559805468497502653237419433359689436319667676032000⟩, ⟨15, 19, 11171297819684470006512366882153694631992796911524498910392518608404073714357049073917107918679493753600000⟩, ⟨15, 21, 9761807313922896564744906889952088339266508498431459768745647085251453617917005708062676044141604685888000⟩, ⟨15, 38, 803104600257116548768174055158029107093962169969496226668118162758168859325128257923900888273868805946304⟩, ⟨15, 45, 5879371527231950258683092405549382667755186340467247288763539871590615556685270244853732464417527316259000⟩, ⟨15, 48, 17500469844672671386878667714616326889011418657223949499274462159125416738970608839028563284939160089536000⟩, ⟨17, 17, 27349673218305158416166105412243996288474111717965217610499788549478155729562851600386117355437647366016000⟩, ⟨17, 34, 5688271752768244374408085055476075046127552842808159734266032119683950082520262739372053730155881840832000⟩, ⟨17, 36, 24384113381310057197124308114978894557669404644194736360218314981623719963858655925696341235641372306688000⟩, ⟨17, 42, 12290767140463322131772297259768468010298253104647948696491538535968754190235551269072989832624653494144000⟩, ⟨17, 45, 55248954134803893239056983773478744835456979026954655364643986208111270316360622289812239340833666162496000⟩, ⟨17, 46, 4722242111862223766417777368226832446061960403364738183388854279609047662564185487591201356745261605644800⟩, ⟨17, 48, 5267325718285541736860088944761162564745824758504388207296969326592038672496792622820726473699058565315840⟩, ⟨18, 46, 10342178059629763248216527152618850108524581515747290006886823867936583868369611837962322565340000076575000⟩, ⟨18, 48, 13237987916326096957717154755352128138911464340156531208815134550958827351513103152591772883635200098016000⟩, ⟨19, 19, 10014675754408154078689670459452586521754636434415292490002074445451925379204574129760182350770900074150125⟩, ⟨19, 42, 74520237566773364458399745305560833914258343692075366676080371416736462774902872591992288046197346752000⟩, ⟨19, 48, 16578017759635007902925373905418910569467144673072077991945788234293405130936184533650828296313315164864000⟩, ⟨20, 43, 561611608571410173963758080530090284681092426552095263404278435495222978549040739806923698093614549612800⟩, ⟨20, 48, 3877509935774948967047648875149240369766265796088402403716773453578720351897100426964824255986764284028800⟩, ⟨22, 33, 8321390159213281054924204648557121055596859965896345630528986482008281907637323992453979245545211188992000⟩, ⟨22, 36, 37810951047886843162343411259794214081636637004213569993790873952832808819450482953102678355643540769600000⟩, ⟨22, 39, 7985843117003222717582218559732747218757972797070037525968154338871097475465628080669183316794567864006400⟩, ⟨22, 42, 8339383743618097787454738105207024475903965694450295563161221528845584548259290559122348341141416758016000⟩, ⟨23, 45, 3587067693456103691768519353063157302156654853461769746904746136388843540410002144573254587823731639462400⟩, ⟨23, 47, 9761807313922896564744906889952088339266508498431459768745647085251453617917005708062676044141604685888000⟩, ⟨25, 42, 607147684942065052933792519491989496952532353029292176653273984319159976809773772764241835776880594176000⟩, ⟨25, 45, 8916308012370841937156571587797309674318374607115739233428750419202509143974461229924355619218210375296000⟩, ⟨26, 48, 4844043100407173292742394034714729848522253414354630225085782432428247075672479700778659595573233437088000⟩, ⟨27, 36, 5365797768750844633528020060836062605638780212543447316639734537988644686479977811183865275500134439729152⟩, ⟨30, 48, 8931654497762185899182658630117098503361951843961033104742741383779449779334141886086015439561098861312000⟩, ⟨32, 48, 745052586245488874002171523919315754551801008089211806727283954626828474055008820648381187420674578380800⟩, ⟨34, 43, 1111435267337723282806837580659249139099013497824236503288826888836123435809196066784316763843435090688000⟩, ⟨34, 45, 2726613736443794665523920063103212605324345324370197684875752807889796301908961977625039391753361936960000⟩, ⟨34, 46, 14724117820576867773350341385918429225317759991469440584588854319201182753669151002191885556236733787776000⟩, ⟨34, 48, 22925844984458981889002135808607934850579438715625191914038674944720008841052909520163655777702508951616000⟩, ⟨35, 38, 11107736987262127332337382725755233955638355135993411244178216347356257432878810691255165752935282840864000⟩, ⟨36, 36, 14154671397293688193078424127413171635292298938049244164211701912939683013328674450327252064986721082400000⟩, ⟨36, 38, 803104600257116548768174055158029107093962169969496226668118162758168859325128257923900888273868805946304⟩, ⟨36, 41, 32445176804254256298757311729616302112763223164414999595774607488464225602849957185486219019764361270464000⟩, ⟨36, 45, 17709031979208744184524234953870542604056497684002121866992682751007031076629068531949302938784317661440000⟩, ⟨36, 46, 4996108404877885116262956993675899451655931342754839763018805594328491965782865631401773078034337392576000⟩, ⟨36, 47, 9761807313922896564744906889952088339266508498431459768745647085251453617917005708062676044141604685888000⟩, ⟨37, 42, 9174843110325017693467334978956920492314876275356011728881776421456613015900170501796278236182811949120000⟩, ⟨37, 43, 16491391726270646210037472449464091834067671677991610912676481177889386615868018334160937405884528935664000⟩, ⟨38, 43, 7209878758687022503588786168967375276311321692222844597757628563790024724616063551575371799850457055840000⟩, ⟨40, 41, 8321390159213281054924204648557121055596859965896345630528986482008281907637323992453979245545211188992000⟩, ⟨42, 43, 1129383490728612781279952264320108433545158444620301260959243654560777470573939330507524804210193792640000⟩, ⟨42, 45, 14048476972427694730638613209761442106599921340574278017518101972446102495483293141525963060184293981568000⟩, ⟨42, 47, 5848736278613502403409551607887330775377057223264424044920296132968002616842081077279205376596222528512000⟩, ⟨43, 46, 4087717364415173304624151664050390332470704748223361468961770469666404176845739429544524675558645921408000⟩, ⟨43, 47, 5830664340673966300477668161907903629722802271170067678489362633680741934599029703164016820657301616204800⟩, ⟨45, 45, 29656882949560816395049372258667190953328239641393619507682985481749274772152565447166231480618326599952000⟩, ⟨46, 46, 4193027846800121208326700601242755519112228524031480473380359360032207758397815478196489148662733062720000⟩, ⟨46, 47, 9761807313922896564744906889952088339266508498431459768745647085251453617917005708062676044141604685888000⟩, ⟨46, 48, 6084125759523610217940712539075978084045167954314365353546349717864915600947941347908340062680824287472000⟩, ⟨47, 48, 9761807313922896564744906889952088339266508498431459768745647085251453617917005708062676044141604685888000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨6880, 8⟩, 235491525830451534190648242153659204504142948871907797869646612088212938908746434734796468069749429952000, leaf132_low0, leaf132_high0⟩, ⟨⟨7104, 5⟩, 20955974145810879000740985627850405452349968350159519349473643009210148720386022056603874182332981744064000, leaf132_low1, leaf132_high1⟩, ⟨⟨4801, 8⟩, 4160695079606640527462102324278560527798429982948172815264493241004140953818661996226989622772605594496000, leaf132_low2, leaf132_high2⟩, ⟨⟨5056, 0⟩, 4017418009780762348722343079129357496553090609568975933309132857591595049007248482299834552007083219929600, leaf132_low3, leaf132_high3⟩, ⟨⟨13831, 3⟩, 5058685208720146231981245241499324400477333767702495796916949679522728069808977383372538521289877953088000, leaf132_low4, leaf132_high4⟩, ⟨⟨13831, 7⟩, 12687276465357291449734187285276921123127364454494411163793335904552430637047839777628766007486079082880000, leaf132_low5, leaf132_high5⟩, ⟨⟨2544, 3⟩, 3720164487434706079358470496942021411299937059095083587878705694977480679074850156020315737371935793968000, leaf132_low6, leaf132_high6⟩, ⟨⟨11576, 6⟩, 6675760630188460558437124353470884516020532617506038036692366308716801443130106907138904335829757853888000, leaf132_low7, leaf132_high7⟩, ⟨⟨11326, 0⟩, 3992921558501611358791109279866373609378986398535018762984077169435548737732814040334591658397283932003200, leaf132_low8, leaf132_high8⟩, ⟨⟨2424, 10⟩, 272747359571104278746195977299381595209360560356425955737177165141167892452072765469146166844581017472000, leaf132_low9, leaf132_high9⟩] }

def tree132 : ProofTree 35 := .leaf leaf132_data

theorem checked132 : CheckTree geSystem131 graph tree132 := by decide +kernel

def normal133 : IVec := tab [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta133 : ℤ := 20

def geSystem133 : LinearSystem 36 := leSystem131.append normal133 beta133

def leSystem133 : LinearSystem 36 := leSystem131.append (fun i => -normal133 i) (-beta133)

def leaf134_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_high0 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf134_low1 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf134_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf134_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf134_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf134_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf134_low4 : Dual 36 := { den := 2, massCoeff := 0, terms := 4, row := tab [7, 24, 32, 35], coeff := tab [1, 1, 1, 1] }

def leaf134_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_low5 : Dual 36 := { den := 3, massCoeff := 1, terms := 10, row := tab [3, 8, 24, 27, 28, 29, 31, 32, 33, 35], coeff := tab [1, 4, 1, 1, 1, 2, 2, 1, 1, 2] }

def leaf134_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf134_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf134_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf134_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf134_low8 : Dual 36 := { den := 2, massCoeff := 1, terms := 6, row := tab [3, 7, 8, 15, 28, 35], coeff := tab [1, 1, 2, 1, 1, 1] }

def leaf134_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [27, 29, 31], coeff := tab [1, 1, 1] }

def leaf134_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_high9 : Dual 36 := { den := 2, massCoeff := 2, terms := 4, row := tab [7, 24, 32, 35], coeff := tab [1, 1, 1, 1] }

def leaf134_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf134_high10 : Dual 36 := { den := 6, massCoeff := 7, terms := 10, row := tab [3, 8, 11, 14, 24, 28, 29, 32, 34, 35], coeff := tab [1, 6, 1, 2, 2, 1, 1, 1, 1, 4] }

def leaf134_low11 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf134_high11 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 24, 35], coeff := tab [1, 1, 1] }

def leaf134_low12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf134_high12 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_low13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf134_high13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_low14 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf134_high14 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 30], coeff := tab [1, 1, 1] }

def leaf134_low15 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf134_high15 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf134_data : Leaf 36 := {
  den := 2663807073964929635307612451932058579978418012217290081053524126143061280664328255237434179088830544266249884524802226321200
  productCount := 82
  products := tab [⟨2, 17, 701606070954085707497632557217749357004560921862958451731005916452906906666427593965373174605467174357798808440338245744000⟩, ⟨2, 47, 250712604599183567978111452297036020829176432719274297050888388700914414472096938407903795344430929067502281045729668684800⟩, ⟨5, 25, 2930496615914549405684746073328941387579757533159834330215279570899027121854818449487324340522088692345667476469612464000⟩, ⟨5, 49, 256678445072900920800152294728310967270763768515473244777422454354490815051485849104449097172544591010647899366735574432000⟩, ⟨10, 43, 768335022696436465189142801741191099704348346611319199142958650951100269095033534707238113660778899567226518321878349584000⟩, ⟨11, 19, 75037223207502124218800962835380499191830974581472941018751806477386356444113520298140220437593763981470753129883879712000⟩, ⟨11, 22, 1090355116821858637499264620545595100032430565785571860206358900797034115206498413652131981484556740473827221959742143800000⟩, ⟨11, 27, 152218367078075737700996238894629012646285691293845108923753664568412323072344569747655875744833064076697813492050155987200⟩, ⟨11, 41, 901901802839437219449561048586887310254853113247861088251066655107914733927073040354952660008038673682950095140265730312000⟩, ⟨11, 45, 47768949584100772116082680454801826226023199535779451376388940093990154128715727320598758474776198905925737883844853804000⟩, ⟨11, 49, 157298826056291359241722685892395834634480078936515163907088189958372169542024876311762490339654193301337278383954269024000⟩, ⟨12, 19, 7358622717862777375048160720044220224613258557022898912059914723611092966204502681171209462802703373873513083179220248000⟩, ⟨12, 35, 261158963124149549977199429476079188363725450749244059428008738230119181741767644174899786817115551111981542755968404880000⟩, ⟨12, 36, 263355072586784443920189515587582581538602232948726339018653357165236093042777963000915989569895840973605023910961775557400⟩, ⟨12, 46, 187299943865601005374272715827375542904609346709223473871025016949413600655423982306685940857900059313124262695296090374875⟩, ⟨13, 49, 102709532512258815550734402487980397214689039212575835312358660483039409535754886925501632576582011519413636591339812964000⟩, ⟨14, 15, 191266551321994644304450234903499248919125297480843234124168279565400601771712334702504935253788282211255411861747095480000⟩, ⟨14, 19, 719310829590016653676072731275064399522878229630410492466105966840346066743942811047899056746725977869855394617477369168000⟩, ⟨14, 22, 5959332044443681006191127920930666043199104245284763772182749731425538375315503289897042115289885058931122452149614608000⟩, ⟨14, 35, 180598062635005112526605707163119167546440650687612841095978924064218010424815591226032394951496855684217744821076456256000⟩, ⟨14, 36, 198898666315352297262635085488981909857813303290624275660371455036058768814530237803603677639915203726885142962945537156608⟩, ⟨14, 37, 201609672981831391721528834928876590823784188549416428485970030768951909383258306952410560064613840906737442185525367632000⟩, ⟨14, 42, 61159165343869716040578845984449156866811215251991338406865311656951379805852728916468878647477570387958942920913009102000⟩, ⟨14, 45, 13386037305860931707374041108824159403567837174081856312390397637925706802844371711477275505198887544433224804577275024000⟩, ⟨14, 46, 305951924640083316588908979401532280395482342761365552009841783684595978610187209485142935551444711486471485770774624400000⟩, ⟨14, 47, 17877996133331043018573383762791998129597312735854291316548249194276615125946509869691126345869655176793367356448843824000⟩, ⟨14, 49, 75546106965382841460728712891600712194981492904775161950444944499119556148728346884625758307392488644723637398952142768000⟩, ⟨16, 16, 118989141411896379975202391354951353545547532459525895664461618196489460038540243642800162235694434094536835474693385624000⟩, ⟨16, 17, 127738805121075253567795089364791013536502904682261831172857607400977592753692665256073790464231255526351673895375423299200⟩, ⟨16, 19, 75639373764105536326729612537145898259419741661447723878778827146649333378541591757322827144809022581322061642654552820800⟩, ⟨16, 22, 1456370987664713473680382425128528628665996990621725867806067139385367554081288352118436970166743123523217573996463138176000⟩, ⟨16, 28, 118989141411896379975202391354951353545547532459525895664461618196489460038540243642800162235694434094536835474693385624000⟩, ⟨16, 43, 8748182015981364235689439016932701876223315591600293616307681871747834659330147686646889410622589889465391580002882528000⟩, ⟨16, 45, 8748182015981364235689439016932701876223315591600293616307681871747834659330147686646889410622589889465391580002882528000⟩, ⟨16, 47, 160955977272889752856038319072870557178851939434579420312126231416750190559880964989968448672784206727626086774071161920000⟩, ⟨16, 49, 258406629141523782264864872614534880749832296298234062154994993443981398748560991158445753135689662669124731287402510313600⟩, ⟨17, 17, 486770245800033564086998763947212921735784099137511877097902905760138687810483174480813214162433791238073223720980534793600⟩, ⟨17, 25, 529648704160555929427443053463767617102573019414256373155751055077224165076286660817866936071202766816580111273507852704000⟩, ⟨17, 42, 8187975688113705152973670637262318815502047943572610879607651014182015329198862614499931840782516254125650828209665153000⟩, ⟨17, 45, 886182176652559740279067212574671875604118678027533901457100542239865801648897099124966880573879620565329844884410809113600⟩, ⟨19, 27, 84387162318890984469929277106314922533579712702501248347381915415434498007371593577105950122531529715170382347757478240000⟩, ⟨19, 38, 476824034872072248348370718337425382114489927977969803703658354260551602024119364734532030770689573220255900763847113629904⟩, ⟨19, 43, 105827184830103733645698293215618921958967066875686866306241906411069861386845685551009334726118333424491953193962225360000⟩, ⟨20, 49, 522727908921963384962212358841445785186420643179413148776626595358558801759425033474092979892970687076572161717205206000000⟩, ⟨21, 21, 435264938540249249961999049126798647272875751248740099046681230383531969569612740291499644695192585186635904593280674800000⟩, ⟨21, 22, 157298826056291359241722685892395834634480078936515163907088189958372169542024876311762490339654193301337278383954269024000⟩, ⟨21, 27, 482338035597194724402333761106437612089053425087492731980618607891676908500844932945247013677043042547560972793739177408000⟩, ⟨21, 38, 212256687160663379264337384912829300502788812561138598100851723501770171614823105225814966178054073413722050686125715520000⟩, ⟨21, 49, 178597118191037726336680246203073244951465882114653494277017793939642867695677009391425786030159248476352832307433847791800⟩, ⟨22, 22, 421296304268809290506875916545266460042438157122997995044326452182755688239767507703561567135617047197450291048837334528000⟩, ⟨22, 27, 379101720664088056418515300852373015366698234958580086266464297430818167044501418963564206670006445162553852387696071600000⟩, ⟨22, 33, 144708702626884639776723142851601306368281574594758515412548522580281116446269920796690591409306377434333010054803779112000⟩, ⟨22, 43, 339276120820301218646293634610664287329520755815726645678101642023541968512445179103381791146270417094026967650944074032000⟩, ⟨22, 44, 131222730239720463535341585253990528143349733874004404244615228076217519889952215299703341159338848341980873700043237920000⟩, ⟨25, 36, 4507312053919332334631868325983092591049068693134161431752435076052818365086345127891671447605039968430138301372043536000⟩, ⟨25, 45, 431172869051533824640848548088444708770798161037443739800654781565735571452151192577894415219565940926788152408190852048000⟩, ⟨25, 46, 311914487047604724966038726402520419588115699858518409604865348997857014640167708534059314699203687828765035049322156784000⟩, ⟨27, 39, 118989141411896379975202391354951353545547532459525895664461618196489460038540243642800162235694434094536835474693385624000⟩, ⟨27, 44, 196010985350839384795914939710514440289396834084655794663579055400217315898344786737783651818587811703106050546156262384000⟩, ⟨27, 49, 62395817135607622210768728555906487165819810395224796901178303944709555853979080392057138255764904644051806431425964841600⟩, ⟨33, 33, 268501894182812640772314320596626772970238686234501319454366543602106617620979148228623759602954874299745480032396163744000⟩, ⟨33, 36, 556387438590516042413501421630601379363465493556557530576030751762603969689754217893269580829276048098314936713940622672000⟩, ⟨33, 41, 186885900941407122988919466077437190919130861824118733207435781891584763143794772805368077812373578670081870491548489942400⟩, ⟨33, 46, 720248929879233495726592110765607866855748085224230984948824099118855006487822344987618359432466046224622781074354969248000⟩, ⟨36, 36, 91157387128505432273410295155528781337604548968747546218597726880322969140282394430630419885213717080151732414440682768000⟩, ⟨36, 44, 119852633004145265170958577068702814746894031243702426111954082769758614320387415222210903616214713006688771871461842704000⟩, ⟨36, 45, 47768949584100772116082680454801826226023199535779451376388940093990154128715727320598758474776198905925737883844853804000⟩, ⟨37, 37, 621867719160431367436996829630496576054947641261440384017774117444123514990675986164203882616086298362119116095570759216000⟩, ⟨37, 47, 279177791147562488359905765658271551578340569185218103702954319295778059783339385563386322326768065118834417758345264256000⟩, ⟨37, 49, 370788330061979361066529299871532210292234376228597060198887131641004376714685490410956620404080540699648520044737559456000⟩, ⟨38, 42, 134802844332069272661498319373131303828668846525352379189902860261355247605321648676416919664016079847900703917602173344000⟩, ⟨38, 45, 87028256745632790375924696243022979531434645945699795940072230097707329597469729152601548277408108367714303878622425830750⟩, ⟨38, 49, 28040225514382372734394044006905344434842101027813572696480938209970691092273999690357661321416617066760123538009239260800⟩, ⟨40, 49, 256678445072900920800152294728310967270763768515473244777422454354490815051485849104449097172544591010647899366735574432000⟩, ⟨41, 43, 297080456193270491795624629812937664086617055499140082472009940142812154695096279247283772364451147361584951982625769120000⟩, ⟨41, 44, 693417432501285738109564052181074174877087524128534097996738665269764899562806770693251959739671239060730374606182089452000⟩, ⟨42, 45, 360418642835542183363367478317541020103443980000801764671864457926437542329967154691559115385982347291074158637388130720000⟩, ⟨43, 43, 277366973000514295243825620872429669950835009651413639198695466107905959825122708277300783895868495624292149842472835780800⟩, ⟨43, 46, 137280270747497033178804173783807415462247786282003949659854593319648175139258123484042716886102187722679771488170233881000⟩, ⟨44, 47, 286497956342602504025330449635771997486430162675486503637957412145352713334103909879741322197082826551679523105746575056000⟩, ⟨45, 45, 623299391989636925945582638349575662894758075788195821834847521909217780423685444097427491203515781987262615377577926313600⟩, ⟨45, 49, 47768949584100772116082680454801826226023199535779451376388940093990154128715727320598758474776198905925737883844853804000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨7104, 5⟩, 262877114197334744384944162564737604076644697135752244029508795718475228990068747097103074888280785000876158168836618070000, leaf134_low0, leaf134_high0⟩, ⟨⟨7104, 0⟩, 225270310686370013510988091387400230131923856037402909612320433822174685307909511254459012730196923580736721869841668480000, leaf134_low1, leaf134_high1⟩, ⟨⟨13831, 7⟩, 178913379214902452894827668850030369341716390886422422802173150518842842417121415934744779326949310388656012126849996776000, leaf134_low2, leaf134_high2⟩, ⟨⟨12935, 10⟩, 409139423113170422052677736034458644488497175770473179510531258632776768920970349073119246131830307587367327424764645788800, leaf134_low3, leaf134_high3⟩, ⟨⟨4743, 6⟩, 162514304373807650993769194045326731008302362720882377564485013232854005402171589717324907128104266023530158966976625424000, leaf134_low4, leaf134_high4⟩, ⟨⟨4805, 1⟩, 186571150309703725197719125493416883204591411508020269692538538284240785088671359807438135640554144685446736381306611424000, leaf134_low5, leaf134_high5⟩, ⟨⟨13831, 3⟩, 59496519111735186817140661902976822201847706749370930899132143003897202419139755688170063108386527583277825578110974675200, leaf134_low6, leaf134_high6⟩, ⟨⟨2544, 3⟩, 360151252191427674158569054875538193745931736100236448336652245340001141982983345596615759603335233823368456404759352016000, leaf134_low7, leaf134_high7⟩, ⟨⟨4833, 8⟩, 21099575634584755720930171727968377990574254238750807177550012910472995277354692836308735251759038584888805830581209740800, leaf134_low8, leaf134_high8⟩, ⟨⟨11576, 6⟩, 206829508144908800222906536115192031908942405171690475980736237666584347949705138278274048033474645298324338279023973664000, leaf134_low9, leaf134_high9⟩, ⟨⟨11576, 1⟩, 108823965806261961677888074875822695541971564379702764372665808150596731859003000574478667828233229646307051386412411696000, leaf134_low10, leaf134_high10⟩, ⟨⟨12931, 6⟩, 2979666022221840503095563960465333021599552122642381886091374865712769187657751644948521057644942529465561226074807304000, leaf134_low11, leaf134_high11⟩, ⟨⟨9247, 5⟩, 321703038773924174768753337844461429097257287751382580654321373481210016876935899382037954099548433954420604699620673912000, leaf134_low12, leaf134_high12⟩, ⟨⟨9278, 0⟩, 40981868059481929381037448933169349558615378425265990864087525076111010057938922624368889623608901866803257478628888150400, leaf134_low13, leaf134_high13⟩, ⟨⟨9247, 7⟩, 23890775101940138204192234804089755348071745270334434136015149147508660571892645476089487224525368801275441579469755424000, leaf134_low14, leaf134_high14⟩, ⟨⟨11326, 0⟩, 92565223223154164818173388517004129311930487948959863534715066291602088354804130251952897412398484911505427123544013776000, leaf134_low15, leaf134_high15⟩] }

def tree134 : ProofTree 36 := .leaf leaf134_data

theorem checked134 : CheckTree geSystem133 graph tree134 := by decide +kernel

def normal135 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1]

def beta135 : ℤ := 20

def geSystem135 : LinearSystem 37 := leSystem133.append normal135 beta135

def leSystem135 : LinearSystem 37 := leSystem133.append (fun i => -normal135 i) (-beta135)

def leaf136_low0 : Dual 37 := { den := 7, massCoeff := -1, terms := 11, row := tab [3, 8, 24, 27, 28, 29, 32, 33, 34, 35, 36], coeff := tab [6, 1, 1, 1, 1, 2, 1, 1, 2, 1, 5] }

def leaf136_high0 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf136_low1 : Dual 37 := { den := 5, massCoeff := 1, terms := 11, row := tab [3, 8, 19, 24, 27, 28, 29, 32, 33, 35, 36], coeff := tab [4, 3, 3, 1, 3, 1, 2, 1, 1, 1, 3] }

def leaf136_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf136_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf136_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf136_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf136_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf136_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf136_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf136_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf136_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf136_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf136_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf136_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf136_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf136_low8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf136_high8 : Dual 37 := { den := 7, massCoeff := 6, terms := 11, row := tab [3, 8, 24, 27, 28, 29, 32, 33, 34, 35, 36], coeff := tab [6, 1, 1, 1, 1, 2, 1, 1, 2, 1, 5] }

def leaf136_low9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf136_high9 : Dual 37 := { den := 5, massCoeff := 6, terms := 11, row := tab [3, 8, 19, 24, 27, 28, 29, 32, 33, 35, 36], coeff := tab [4, 3, 3, 1, 3, 1, 2, 1, 1, 1, 3] }

def leaf136_low10 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf136_high10 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf136_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf136_high11 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf136_low12 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf136_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf136_data : Leaf 37 := {
  den := 23850532752758444320889804983640726044468306247761760516183958510076638779439769963505447128989396137079686616948
  productCount := 78
  products := tab [⟨1, 43, 2129203879036281535959621594824351678736320320999739225580141010317396666736618150085903705479584747061646227500⟩, ⟨4, 36, 639257481631405738535196413550994163685869597540248047213804573726994616959618689349800459826970898418508238000⟩, ⟨5, 36, 639257481631405738535196413550994163685869597540248047213804573726994616959618689349800459826970898418508238000⟩, ⟨5, 37, 1954025232132293155409097543878936791455673231044576734111005662980246305526849566500240725028756035430487374000⟩, ⟨7, 45, 3097379803802664266563789759091608602998490802594563176889915474319192208530878081320367505350531558484160305200⟩, ⟨11, 38, 2044035723874830274521236731031377611586867508159749656556935369904700800067153424082467557260401357179180378400⟩, ⟨11, 46, 5398141392390253055215871526691831686170378017554598515984804904985783293563942686769055466355698213589047160000⟩, ⟨11, 50, 3089728125998467434984986813690932000239277544725181067037377767621946635358673216614644717492165380895109720000⟩, ⟨12, 17, 9534054403444223374645648279510082947832533317117870392056647441789962148609818826757401281610389095860806274000⟩, ⟨12, 34, 3029752404923757988873691056241864355972337768242251881645184257304098863487515662745187567797179607294276927000⟩, ⟨12, 36, 7079976629670090820474761796551344719505164622044468887305199074628117782913978426444120325382065550109096864000⟩, ⟨12, 49, 3368642885044393389412539531323730379529170198915034579657686509006222693877608878103389114522985299009726470500⟩, ⟨12, 50, 8587898675012488865904526296528018764807266630109612802278108161552207637582501892525771730787518324469972172000⟩, ⟨13, 22, 4646862084611944628372690212944281008496911501419559354842140723159508956612336656461569714399984527206059604000⟩, ⟨13, 45, 1405003324001011255575903167030591298834922199080082699172628080693517800470787518145857476991624075131124517000⟩, ⟨14, 15, 749123040163550362389982048021970852414035212414567936958039140802769926726181883171584968629466465981898568000⟩, ⟨14, 17, 4025797957954190809496127540149612894505317905855851026086150486604419676117924037753820511521829913153977125200⟩, ⟨14, 22, 14100592879820048733647201887522167184799856148283666287156574286304197700837783569220580269771542133911621196500⟩, ⟨14, 27, 6979634179084786303243247374253484527369791491277193949218803702113612488034182423696230683328199756221591536000⟩, ⟨14, 28, 103383309733553554347172378014592798273902258360680979739151355414255098269292441969488966046407583094322707000⟩, ⟨14, 36, 9360537427090344247807532693508177847453879242974554501989704030404704598438366147667374794930809953437368088000⟩, ⟨14, 38, 8721219088532609171290610052400544476103968034814931867976257578260056746953187942751861577644379123964502947840⟩, ⟨14, 41, 6958034957487264860218179853643504690194022905760421023646508553610166295542476288874889562734345910822143640000⟩, ⟨14, 47, 1837603628001890614572507043659265336744761215741981594336065656540127981379694263331582042137196783453553872000⟩, ⟨14, 50, 10016913332592644782061112381187976203162373787004023774376071502476497158642533884127287313225196786176412992000⟩, ⟨15, 21, 1836914268131438486043844104915864336868528342958784652384957966535173575484466167446875934080874213696099744000⟩, ⟨15, 43, 4944441154694161306257792826439815568089333941756458649347204518637976553067640239905907760834793497029760487200⟩, ⟨16, 22, 8816825611473673527653466539965524971861839955138367029010749848836870505869477894271293830201343069055271016000⟩, ⟨16, 47, 6979634179084786303243247374253484527369791491277193949218803702113612488034182423696230683328199756221591536000⟩, ⟨17, 21, 4934770247057869405985723202219125797565261571703837650445327897368336890014055846872985056080095006407663716000⟩, ⟨17, 25, 2788982935115335299462989316482369666739592111455452410502399297634632887073029439511664424516606286709074801000⟩, ⟨17, 42, 7764166703090440577638806187638566121531512240296723501650374660878320868472133161243481419051136938122468104000⟩, ⟨17, 43, 3882083351545220288819403093819283060765756120148361750825187330439160434236066580621740709525568469061234052000⟩, ⟨17, 44, 4525723865513614476433881813232490575532966988869518704298810673025006637618271571569453715588723199593805704000⟩, ⟨20, 25, 639257481631405738535196413550994163685869597540248047213804573726994616959618689349800459826970898418508238000⟩, ⟨20, 43, 2044035723874830274521236731031377611586867508159749656556935369904700800067153424082467557260401357179180378400⟩, ⟨20, 50, 2770115753736091533652517792054308042638768256007741537926486486150310006825014320515801992583540559813535698000⟩, ⟨21, 27, 1836914268131438486043844104915864336868528342958784652384957966535173575484466167446875934080874213696099744000⟩, ⟨21, 46, 104135735568586695208505510314553444549549290808720870421386809238230754006332416074070399569307201603015012000⟩, ⟨22, 22, 1405003324001011255575903167030591298834922199080082699172628080693517800470787518145857476991624075131124517000⟩, ⟨22, 26, 325301243218974387865394443028778178828969820291250819773838962331807927257976498061393053009262895248872708000⟩, ⟨22, 33, 307704302518791654229003378864938565185119839938026830019323604071675389257420945560801567759630311833425003200⟩, ⟨22, 36, 2809927454961749647456201345578414478215523460122283591130580253032009615664091690040375109129262206341209036000⟩, ⟨22, 37, 1476868555805129342246673776519331729076121636132423856285824584205582241700007634886543043800775722552048968000⟩, ⟨22, 42, 1966401183637705286583398654290555673315702125540988550160969808628960040044612864247251398164054279145388420000⟩, ⟨22, 44, 6537787369639906010898239061209458584564276309311276578641244570810325224047316406737199976825237030108127257000⟩, ⟨22, 45, 1966401183637705286583398654290555673315702125540988550160969808628960040044612864247251398164054279145388420000⟩, ⟨22, 49, 1836914268131438486043844104915864336868528342958784652384957966535173575484466167446875934080874213696099744000⟩, ⟨25, 25, 2818745218941755137981691517164957619883563805708441384826596718261189562156761433837572938969625999875752579000⟩, ⟨25, 34, 2683488508335285685227996404428278032226378650503615655069913217643642388332554475931932465931578734579782438000⟩, ⟨25, 41, 2439687211253099535151428086749747053214873082505753072307389238334861425632505407706499461955858488275822882000⟩, ⟨25, 43, 1180873458084496169599614067445912787986911077616361562247472978486897298525728250501563100480561994518921264000⟩, ⟨25, 46, 645161576172917371216622815906697342334532329729780703221878398316613979981115559705388056650327081674791402000⟩, ⟨25, 47, 2045138224265269773051183460659765625401099907031464731884096607968295568567729019241088089923432857371833658000⟩, ⟨25, 50, 766171355669280424184667047776152250661744179765368010489882066363207796544582274087136433778999170027002016000⟩, ⟨33, 33, 5831120750154263989599222047002238322942928454650266225164344653861161067473386546209884380958161503371594928000⟩, ⟨33, 36, 319665997925018139447020936488374514770064176879317417245275862138804861493969480978044524147069023687539380000⟩, ⟨33, 41, 144967072615236189682357214966764369616089894195726925996945770915227007096961235750529613990099387033984424000⟩, ⟨33, 43, 2545475199207419723888806041452932793455555979262609591030640488739000060008721024372361283854245135813024254000⟩, ⟨33, 46, 5059990394886222003104041907700223989467490645199380277261040989224872078597610191968853511845601398899441623000⟩, ⟨33, 47, 2260648372840371055058169332585762522255996049486890756962776305058378148821861397732825390881445816995856526400⟩, ⟨33, 49, 319665997925018139447020936488374514770064176879317417245275862138804861493969480978044524147069023687539380000⟩, ⟨33, 50, 409643151205998705323274436893813918068533774641422221559467620144500364839634019550269571802698022502167028800⟩, ⟨36, 44, 1491946693847420684732957856151392336745207700204055416995812227612916493826344746134865320973787738001621736000⟩, ⟨37, 42, 4267116158395819847117442050977228313213893485848148141244454376505212133746187703648641372944771067730906550000⟩, ⟨37, 43, 2197614165560734915321711553910862604404311683741698468444359737672550880935627799241839341346799300578695384000⟩, ⟨37, 47, 2943468458717938993644598221464292027843013531624744100969366484555932463137149107901182361047928035268484994000⟩, ⟨38, 38, 639257481631405738535196413550994163685869597540248047213804573726994616959618689349800459826970898418508238000⟩, ⟨41, 44, 7233395117036276109974736631281398611640507594665042067178628628956385795251491687715657352909038043757348846000⟩, ⟨41, 50, 2277011838639058241294625003600545382369886815541398542142994670130397880504914997149931601421264307567345023680⟩, ⟨42, 45, 3882083351545220288819403093819283060765756120148361750825187330439160434236066580621740709525568469061234052000⟩, ⟨42, 47, 187983765896896928400038663326834652717260713025202201898066503613607994000169890728305011835134509200037234500⟩, ⟨42, 50, 1669545026989368510537199628794350574423965275734800746996173264516378744743112079231412895080334790172475788000⟩, ⟨43, 43, 3962578430334589220877005474572006647754321061864579747946544711093197079876597061701413582810454416153165832000⟩, ⟨43, 50, 6209912871537193363362277368554950125560956428205002514050596961574580161000885891733999622555612803383208976000⟩, ⟨45, 47, 4070055107234738166815122817798856862815196921295655365820500315875946705261920079202669775474436997267839134875⟩, ⟨47, 50, 617495378975750206236378543899737996102074647964412658269357787455797405692296657090264551823425810738470028000⟩, ⟨50, 50, 1113964105571923073484757041998069113581078313270451802448848860761212373739019599629718478437761985313913182000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨6624, 9⟩, 23847083445206353202747761862032738801846787595197079326497579315554842667450123280962121501371349167090437748, leaf136_low0, leaf136_high0⟩, ⟨⟨6880, 8⟩, 4384441350912378839967077293019472156393355566829956288728254492994388113746435222060300365722983479151156716000, leaf136_low1, leaf136_high1⟩, ⟨⟨7104, 0⟩, 3696575872042476661964396652273140163922637237950130012149391665464794958940403725370585267695092586507025898000, leaf136_low2, leaf136_high2⟩, ⟨⟨12935, 10⟩, 928676406767424046838577652485280509668581436252459278361519083220494568412522186184894856798884251291421776000, leaf136_low3, leaf136_high3⟩, ⟨⟨13831, 7⟩, 2175426780798270095862671116744326056981404411109202386597354233174171559732747966739038797469210836258827462000, leaf136_low4, leaf136_high4⟩, ⟨⟨2544, 3⟩, 918457134065719243021922052457932168434264171479392326192478983267586787742233083723437967040437106848049872000, leaf136_low5, leaf136_high5⟩, ⟨⟨13831, 3⟩, 583133314618945573812364833177119739041298538363892544663389970393232960980118844708211465284498885681748156000, leaf136_low6, leaf136_high6⟩, ⟨⟨12935, 6⟩, 2922107408074581307942331383094152501071366930679078734373647042891931425448113697808034606506066728925166315600, leaf136_low7, leaf136_high7⟩, ⟨⟨9247, 9⟩, 1920813712151879513291233098309627897413191098093381769459531464626757844034736373694517385368816878200293618000, leaf136_low8, leaf136_high8⟩, ⟨⟨9247, 8⟩, 1785098376896444865464803671054274113765882372769071197185039526500266533647897903949179920448143219801395532000, leaf136_low9, leaf136_high9⟩, ⟨⟨11576, 6⟩, 319665997925018139447020936488374514770064176879317417245275862138804861493969480978044524147069023687539380000, leaf136_low10, leaf136_high10⟩, ⟨⟨3384, 6⟩, 3489817089542393151621623687126742263684895745638596974609401851056806244017091211848115341664099878110795768000, leaf136_low11, leaf136_high11⟩, ⟨⟨11326, 8⟩, 702472225517706528453034845548251220519517774122084507292176755031848078576050143160124509342721913449175685600, leaf136_low12, leaf136_high12⟩] }

def tree136 : ProofTree 37 := .leaf leaf136_data

theorem checked136 : CheckTree geSystem135 graph tree136 := by decide +kernel

def normal137 : IVec := tab [0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta137 : ℤ := 20

def geSystem137 : LinearSystem 38 := leSystem135.append normal137 beta137

def leSystem137 : LinearSystem 38 := leSystem135.append (fun i => -normal137 i) (-beta137)

def leaf138_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf138_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf138_low2 : Dual 38 := { den := 5, massCoeff := -1, terms := 11, row := tab [8, 23, 24, 27, 29, 32, 33, 34, 35, 36, 37], coeff := tab [6, 1, 1, 6, 6, 1, 1, 1, 1, 1, 5] }

def leaf138_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf138_low3 : Dual 38 := { den := 2, massCoeff := 0, terms := 7, row := tab [7, 24, 27, 29, 32, 35, 37], coeff := tab [1, 1, 2, 2, 1, 1, 2] }

def leaf138_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf138_low4 : Dual 38 := { den := 5, massCoeff := 0, terms := 10, row := tab [8, 22, 24, 27, 28, 32, 33, 34, 36, 37], coeff := tab [6, 1, 1, 5, 1, 1, 5, 1, 1, 4] }

def leaf138_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_low5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf138_high5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_low6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf138_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf138_low7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf138_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf138_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf138_high8 : Dual 38 := { den := 7, massCoeff := 6, terms := 11, row := tab [5, 8, 24, 28, 29, 32, 33, 34, 35, 36, 37], coeff := tab [6, 1, 1, 1, 1, 1, 1, 2, 1, 1, 6] }

def leaf138_low9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf138_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf138_low10 : Dual 38 := { den := 2, massCoeff := -1, terms := 6, row := tab [0, 22, 24, 27, 29, 37], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf138_high10 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf138_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf138_high11 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf138_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf138_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 30, 32], coeff := tab [1, 1, 1] }

def leaf138_low13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf138_high13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf138_data : Leaf 38 := {
  den := 3125992955593165092496825401833583561158938611946620568496886316795584637527642760151720324912968118744263502800407960
  productCount := 87
  products := tab [⟨0, 17, 589205098233348630184677101798340627765536371613357173073209031826027963756463289741247746606706117498925683845665920⟩, ⟨0, 41, 538607234454683665642506086897931196712813761048140848613897673682469416783437112532210896933137889243003878000060800⟩, ⟨0, 51, 565645461444665115346322146800951507789451674820383967316010560906048655863620337406992111518833462855202737563214720⟩, ⟨4, 14, 109993188183427023744087376058133529951291307816497390143593666034362170669459597243548558635151617276640474984662400⟩, ⟨4, 43, 299104517234737009250474483669309304257185120831752359531671428226709840243871522347629382559825535063652676967612800⟩, ⟨5, 27, 53779534534637090762977996979377392930745829864077253259247184058979159131345906442770047954252417521037951279354880⟩, ⟨5, 47, 254379723209609713350705783834378982994020768019050857552542431640476539083713618502773818375161082875332093492723200⟩, ⟨5, 50, 314979754745803877006831054827689349054310976818421927963033602818715723996375165787903200709161582771117313886145280⟩, ⟨10, 43, 477529836797506228031065932977687705068481815928766364367285297649327508467779983338566204699316692259668642766935040⟩, ⟨11, 42, 541287522913555134302700618948278954822441794086491834752163216178036991257052954456451781357735371153304055084416000⟩, ⟨11, 43, 542373127553726909991833833809042760562057698804109332368503842031379136342130066258766493419227097877165625717281200⟩, ⟨11, 48, 870659320215278852068426759380089066074367495598569703647214189163427169035156005301624603038514406661527752652193920⟩, ⟨12, 41, 641355720576324012364092125615053456427332003346705777823371321099916329856255545907474268006154638691085136647220320⟩, ⟨12, 43, 746443396105426304730932222151851106130144641954674962631769603039676193965246200150986516737300401424364734356374400⟩, ⟨12, 46, 7718359123026619507649619936855088800245929286048124310354919934390527467924643980212367993434374736815631896574080⟩, ⟨12, 51, 2306515473852032509179177685984462458947278674024866662841984811461557625851655744766375600368058780574613104626700800⟩, ⟨14, 19, 91435040433660867293545771829654434050445378013879059471846217869928003641959219363393317362805755565932897056307200⟩, ⟨14, 21, 527711682621126453111721595360140668132943455541258047606362993578732998976331706969681095551101846925184896928669760⟩, ⟨14, 27, 725735985244895954872969127525693466373318603880750676886095876321194927091046777361213511911835274378014571131177600⟩, ⟨14, 35, 1247840491652844655355268341766936696915139752963221070114827329210432085163865693943756393832141009882138178050988800⟩, ⟨14, 46, 6969755729823368786171897601842387879820738820177235999317151780218870957657705266412506214806960464683012080518400⟩, ⟨14, 47, 874596831903383379635424752738425301657654423301506341401547124267667056644673886757787634915598324565869182408072480⟩, ⟨14, 49, 283287899687336394116702456744884431121526373326985062578495420716927328471171698586232069009021035262186239453945530⟩, ⟨14, 51, 114745127563126551412388398727550903020341318028957932600548948746528809353518205556772300592047183934973215014140800⟩, ⟨16, 16, 186623011631389904513319168622466326214901573782059125116044332741979917881163033551403524617368463785691398096268800⟩, ⟨16, 22, 1046630171258631997968112524919523760301205812784427571102815593781751213563442236156029811609683627815959012760882500⟩, ⟨16, 27, 366357730976537487589122370975381954696604725700777407333969829762509283237793032759395275304796006343372116734646400⟩, ⟨16, 37, 13831572764715844692911929532859783026989386552431373211034259174460900993404782353920393970535052072612083708462400⟩, ⟨16, 43, 78366069647442975223907701030186068737873014617396693903185746966165661895780856010791312913839264389116931094742400⟩, ⟨16, 45, 398763025952848883214126625330042600992177886208072815359758949982771606059127317658039276024428436732696172838398400⟩, ⟨16, 47, 721744845295188101854162588167073358325648988152456429270942123038015938264279501051371821414128583033898558316147200⟩, ⟨17, 17, 55001796683151570098500224183454151860990053270079009015139165514865049111603767952833003589576336101061541081158400⟩, ⟨17, 21, 191468748950713610422786177661265385284396354992112591081108067080819609490594031093683642766554462512483651442310400⟩, ⟨17, 41, 541287522913555134302700618948278954822441794086491834752163216178036991257052954456451781357735371153304055084416000⟩, ⟨17, 44, 289687983033423661046806317242093472966126850251138113932825281589247922098938954559048251305300939744922908359563800⟩, ⟨17, 49, 593873745994535231547133969234705019086280051284013709890002906868908460614927269980070801567359921459648360954016000⟩, ⟨17, 50, 459366857483358483600437057532181897950120630088993204922736363837113650913579617531994159609239399658865833844489600⟩, ⟨19, 38, 120571795728994406165926562870729137186698909632766056191044356403657739802508545605174634297435553924398478270053664⟩, ⟨19, 50, 473192062748856741833656745211322301904985527101069639485750022583162383526664526585038065285552377786884955494094400⟩, ⟨20, 22, 190007840763920015526550937857285568406054200365361177875501999561319749725086088571698588544252107491608349924485440⟩, ⟨20, 43, 701624196557611406521105505756270526613596655811108234526150249145372492362529452325326845972506163347574275415762400⟩, ⟨20, 45, 335844303989546708328721065847454896969378658603664252016683086401372951393580583105934855251503991647390925086467200⟩, ⟨21, 21, 190784792407207285013029337875784237245515576014288143164406823730357404312785213877080363781370812156499070119542400⟩, ⟨21, 27, 176334819964531230290149009326612413359464692150484070782723940039537435228739943240236407234616099756480205637115520⟩, ⟨21, 43, 190784792407207285013029337875784237245515576014288143164406823730357404312785213877080363781370812156499070119542400⟩, ⟨21, 51, 127189861604804856675352891917189491497010384009525428776271215820238269541856809251386909187580541437666046746361600⟩, ⟨22, 25, 694190451178065705318992080357970652931693387316309691131456130003328890017397999470297219728635552293251679953175400⟩, ⟨22, 33, 591509883896591137267871770989509118897300257508812399668567310165274056019059214422766903474732434077645491410791200⟩, ⟨22, 50, 183095260346557986722998172623479342945131070124304546339889075120925451914825819658392435626997547670466667195088000⟩, ⟨25, 25, 152563827525245796810083609032229091705795705046652176788791174404074444809912355309805217814146752975374406179945600⟩, ⟨25, 27, 13831572764715844692911929532859783026989386552431373211034259174460900993404782353920393970535052072612083708462400⟩, ⟨25, 41, 828521432577899689598861789525875450885955587722515392575638211119819503433875062099776418556041566917627307757379200⟩, ⟨25, 46, 534699483983357259312832223257132138595984443303202295973929650717975356823990138892343651124105039333346078098191200⟩, ⟨25, 47, 63594930802402428337676445958594745748505192004762714388135607910119134770928404625693454593790270718833023373180800⟩, ⟨27, 27, 179725241180948388535414148016297139619689605962599034249332221880880044119641607259975878943625892228930730404825600⟩, ⟨27, 41, 113984386385912452728991348570241173276560049622136112052920999915060110064986593144241213516298804814962342870400640⟩, ⟨27, 45, 344979362154196540831771864069570354146127177210867177790525644364819859461631891412870366733570195162401385107010400⟩, ⟨27, 49, 141643949843668197058351228372442215560763186663492531289247710358463664235585849293116034504510517631093119726972765⟩, ⟨27, 51, 113984386385912452728991348570241173276560049622136112052920999915060110064986593144241213516298804814962342870400640⟩, ⟨28, 33, 144385008998881334900604899511607896725154797267874842757216747040561830231384795010901110269788534337659626702656000⟩, ⟨29, 43, 162774534321427485790974184534420018321870846632970273048877137192327330075413984896189631062385936931037422941033600⟩, ⟨32, 43, 661605754341767219738237809927122126382245724917659121709937748550815213731132832051407738000311597585875864221869440⟩, ⟨33, 33, 320691822837049025035452343386740710306591227693367403340601569709210568732060725789238232846374357588210114915168640⟩, ⟨33, 36, 331750996386592591842249359169309534306534673572965343115479406148579398116850728925271512184163595750573236451401600⟩, ⟨33, 41, 724434633795082479860508939612123050776269145040438087066916007746967236271026839394208351643319065680262089944960000⟩, ⟨33, 46, 713157403396045642622789678181958922137477359647356404003900286560796892476889748089704247590073682137329594705994400⟩, ⟨33, 47, 60763323981494661134736208790144273600208233796210395488647263846335793996944551420894344138376449061971875298083200⟩, ⟨33, 49, 141551793727959889838404350540059364412057420113939185465377022192973447147599131108800409238079476305373475537169920⟩, ⟨36, 41, 556096332502699567222302805693090360190225579019046800042552587186681399508425157927430179149597942628252939610310400⟩, ⟨36, 50, 183478819587600183295975204368500860936280949441165737682024020614261777960339091138309226104793234232780293019646880⟩, ⟨36, 51, 887750619709848727486342567466437289443448761925968377357067686316542256780069159601321459461441079837350296840614400⟩, ⟨37, 42, 521512848081487064823400953120369467377420930553784318980061575064397147405601823909223618290043229704638123021784320⟩, ⟨37, 45, 73121296954989026914575346770206104423382487973087493466520294115278681275075574549380328358851971190884933757017600⟩, ⟨38, 38, 141643949843668197058351228372442215560763186663492531289247710358463664235585849293116034504510517631093119726972765⟩, ⟨38, 45, 109993188183427023744087376058133529951291307816497390143593666034362170669459597243548558635151617276640474984662400⟩, ⟨39, 50, 13831572764715844692911929532859783026989386552431373211034259174460900993404782353920393970535052072612083708462400⟩, ⟨41, 46, 656751909417794358594713996092824290503010709364143737124581094417317764758506554961229911754037309649727505596926400⟩, ⟨41, 50, 648413853880270341610131383859327661283818238937819978828113784581074188365743697842299088240996156295641397874729600⟩, ⟨42, 43, 42821033490764121926001316088031657042460292614376580077996473608604981157664120712137110100560572170004533124828800⟩, ⟨42, 45, 55001796683151570098500224183454151860990053270079009015139165514865049111603767952833003589576336101061541081158400⟩, ⟨42, 51, 731726461803787663997681665361964176989607060123944369310332999397978376523754871719571403871938616200920158734200000⟩, ⟨43, 46, 406993403304622468070638186905414809069025855300476139041499937227536674438847411325483997628474443626661530025497600⟩, ⟨46, 50, 509360016679200905677814762127501563346586828888421417936703588973785590600875221595934508316712698870433386210296150⟩, ⟨46, 51, 57511799309565233019661940763254638949884440621689757442417341718916430321061876410998001769259383185038555852719200⟩, ⟨47, 50, 860379681413259567752292118253362953987031617917128586115493439445158744684331063022716621329754238064054949831177600⟩, ⟨48, 51, 918759441877611837604032830141372682904130824773214154417449022729747288030341088253063505808583206329557652166246400⟩, ⟨49, 50, 987567072647309370685038185393168738005357087892397733234837732075216184244509603786702594042432203596997496322748800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨7104, 0⟩, 384101871651795300204210498034082654412238598588041950974133074382022719874367576897627254261498883961530857911863040, leaf138_low0, leaf138_high0⟩, ⟨⟨7104, 5⟩, 590599494272929376835339654980336413885206520160498697881594369301145736989787084519277281585288977121367323776996800, leaf138_low1, leaf138_high1⟩, ⟨⟨6849, 1⟩, 73206919082570981278643936169234448807953193462517338306645025138832871768371915971569298298382242819914073023712000, leaf138_low2, leaf138_high2⟩, ⟨⟨6787, 6⟩, 95392396203603642506514668937892118622757788007144071582203411865178702156392606938540181890685406078249535059771200, leaf138_low3, leaf138_high3⟩, ⟨⟨9277, 1⟩, 80266530680262562354872652410376030461901318823524716437214502598726027448174970921181401814745494766599082062803200, leaf138_low4, leaf138_high4⟩, ⟨⟨9247, 5⟩, 77077860283375419466802368958456982676428526705877844140393652495488966083795417281846798181009029906008159624691840, leaf138_low5, leaf138_high5⟩, ⟨⟨11326, 8⟩, 76335419898065467658073164210654724398036663268607822849664043307159062869584391013089353781219090803671084691392000, leaf138_low6, leaf138_high6⟩, ⟨⟨11326, 0⟩, 278048166251349783611151402846545180095112789509523400021276293593340699754212578963715089574798971314126469805155200, leaf138_low7, leaf138_high7⟩, ⟨⟨11326, 9⟩, 8129871117882395060073071715022915381273345541871236269684636081737746747748974803604704908558964287153006288979200, leaf138_low8, leaf138_high8⟩, ⟨⟨12935, 10⟩, 456258370113292507807442249705167221539266302367657818852765803841746439765557512967801077826600161613570616515817600, leaf138_low9, leaf138_high9⟩, ⟨⟨3384, 6⟩, 410952720117182402880353147715527950021714834077195929067496329696374959256634330886091705340078077312565056044962600, leaf138_low10, leaf138_high10⟩, ⟨⟨13831, 3⟩, 426263924294424668263376737421769676922672912843112319867328532740204130614929201634455777819216604783226943378977600, leaf138_low11, leaf138_high11⟩, ⟨⟨11576, 6⟩, 70824489996052708355466646382470485283410123520791748306140408460782286034200389149013593019052810406825211326956800, leaf138_low12, leaf138_high12⟩, ⟨⟨2544, 3⟩, 98534921630377876214505202346046758650965695070255673940346233292844288163885808203906806611833403569456083288328880, leaf138_low13, leaf138_high13⟩] }

def tree138 : ProofTree 38 := .leaf leaf138_data

theorem checked138 : CheckTree geSystem137 graph tree138 := by decide +kernel

def normal139 : IVec := tab [1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta139 : ℤ := 20

def geSystem139 : LinearSystem 39 := leSystem137.append normal139 beta139

def leSystem139 : LinearSystem 39 := leSystem137.append (fun i => -normal139 i) (-beta139)

def leaf140_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf140_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf140_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf140_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf140_low2 : Dual 39 := { den := 7, massCoeff := 0, terms := 11, row := tab [8, 24, 28, 29, 31, 32, 34, 35, 36, 37, 38], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf140_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf140_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf140_high3 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 30, 32], coeff := tab [1, 1, 1] }

def leaf140_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf140_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf140_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf140_high5 : Dual 39 := { den := 7, massCoeff := 7, terms := 11, row := tab [8, 24, 28, 29, 31, 32, 34, 35, 36, 37, 38], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf140_low6 : Dual 39 := { den := 4, massCoeff := 3, terms := 9, row := tab [1, 3, 7, 8, 27, 28, 29, 33, 38], coeff := tab [1, 2, 1, 7, 6, 2, 4, 2, 1] }

def leaf140_high6 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf140_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf140_high7 : Dual 39 := { den := 9, massCoeff := 9, terms := 12, row := tab [8, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38], coeff := tab [8, 1, 8, 1, 1, 1, 8, 1, 1, 1, 2, 7] }

def leaf140_data : Leaf 39 := {
  den := 334131963794595770028590086949865742238240776689972415456065347618054108948796493000106034450
  productCount := 79
  products := tab [⟨1, 25, 54065308016368958485555599409576597273913632022483665214562398601493680819395901119390436000⟩, ⟨1, 33, 12938987324337935352554124478458780442398011936506051261397628324456565755883383571279860000⟩, ⟨1, 42, 31730911370097008375354329897806069658073520051855632643124605145929727180449781073275290000⟩, ⟨1, 52, 17342404138156992529324019884113793855727846245042203858396780483726131793708951926903700000⟩, ⟨4, 36, 15837981516182313564751671166337969332667255301664944379956855897421245131482008186863430000⟩, ⟨6, 47, 12295995766008483129857787751435134694295786025684856431654762653368277123496896368867082016⟩, ⟨10, 50, 38619809917018612603313372934915395907960022515275270346652011743876672438855958443069760000⟩, ⟨10, 52, 111124789592959805976360835103590694475548430170155044723419370330337444493535053500852170000⟩, ⟨15, 15, 52028381433961247691951117557288069386115505559949330968777021382454682953205973337295320000⟩, ⟨15, 33, 673649838162281027012720664853344949503406930754999585359767413951189796825522460601501250⟩, ⟨15, 38, 1402435759615913491703292548865725477245287881026148139930512643524827446906439204442160000⟩, ⟨15, 43, 27734137210665293191164025474752731201689670319146544194100147761721711161006489919467340000⟩, ⟨15, 52, 2804871519231826983406585097731450954490575762052296279861025287049654893812878408884320000⟩, ⟨17, 17, 53540169926820578716643057232735878716614988822973023425151366217414443674109179776708040000⟩, ⟨17, 22, 44723195450384356324331242723272511603314679597557583091760841942140051821106809729490817500⟩, ⟨17, 36, 109721843476963740055016921840362942027883289928142696209206931422992007085923432453631740000⟩, ⟨17, 42, 5400085975409961848861566864925399514403068083304723948904155754663274977381157825589408000⟩, ⟨17, 45, 112479513571967398411312092000859497311143113665864485222842749196761036966986245302809080000⟩, ⟨17, 50, 11112132192805332904301575737672607515661703316490727105292310186093938116443021873041277500⟩, ⟨17, 52, 92645225015627157969531256526376385418977636804196670248386922165941811330695488945268281000⟩, ⟨18, 47, 29277574565475696770936205894173852788932296837194286469962290236126189636403867729099200000⟩, ⟨19, 22, 9089508153658634096798407229794861124964359022156686461872813855271766573053839511924500000⟩, ⟨19, 38, 4208190424792082989903141684726185074983499214791936956403584852894082358003263733732300000⟩, ⟨20, 22, 23629105483561822012698126834369703952526132165620670538851333467918860674507607723021056000⟩, ⟨20, 43, 97207882381907296811395554207575899366089118566840315558317052984589623403444317192782220000⟩, ⟨20, 47, 82238615699095126822647592627741911494625898080190379673661933109690171960827292746201860000⟩, ⟨22, 22, 262874862495326078690888990739082803810828027895311192663963648381275815586600418862040580000⟩, ⟨22, 28, 44723195450384356324331242723272511603314679597557583091760841942140051821106809729490817500⟩, ⟨22, 38, 12515664643632481101185257482769069391000867925763715338443442714589187961907096067111660000⟩, ⟨22, 41, 166851794398263260861735625618133213444307441280844954771815904459818575270950860688649740000⟩, ⟨22, 46, 6903519002654780772692344003455766424663013174679334593769517299995664033583866538395550000⟩, ⟨22, 51, 110176592496679272797287383220669486051539968019688380460737132564499765735981138987342083750⟩, ⟨22, 52, 45256844458902291935794075328706563293439257549742219982440628109596935284139998851706620000⟩, ⟨23, 23, 1402435759615913491703292548865725477245287881026148139930512643524827446906439204442160000⟩, ⟨23, 47, 35931602222058873030772976005122334834215892089476721602224699691675924519722741737731532000⟩, ⟨25, 33, 3480524163838451972899056768408948905767602475567497857692131638747813950265199379774423125⟩, ⟨25, 34, 90137481601174421326055572495353616313088421320743386379673437044408502674775023937599944000⟩, ⟨26, 42, 37594052798053184716739338722499183133590759862281112507059491265212980964378683521601340000⟩, ⟨26, 45, 37594052798053184716739338722499183133590759862281112507059491265212980964378683521601340000⟩, ⟨27, 47, 73429819527352827463640277308733930896902338953565618519805679882962729711789693109577210000⟩, ⟨27, 52, 822981083075101944330811452628716982644556250380492104281883343152192461146451084872770000⟩, ⟨28, 52, 4788491843242710994561759630422502953157975380398595778735671553946037027116452649880735000⟩, ⟨33, 41, 108319371624399822968340841231738896141849777435700639210371594843539809840410283442705184000⟩, ⟨33, 43, 12969938473749203655017557199838153408553579650173892201677148583577805774001186598198220000⟩, ⟨33, 46, 31521728276272772584746174506345197637140550722120735314947607294319824455231994382862700000⟩, ⟨34, 50, 65436900690809582825270669046323170674737944135833570226019245164379031642622741949719570000⟩, ⟨34, 52, 10023909591854741681949283493017772848610695129634393830153339119593704176763774213750338600⟩, ⟨35, 38, 32193083543820164292940565646946870203448818029589838196908966070365175686022939496493650000⟩, ⟨35, 43, 12295995766008483129857787751435134694295786025684856431654762653368277123496896368867082016⟩, ⟨35, 47, 79041581011040973836159224676125807408399746541919951348879376570272936160861302043909480000⟩, ⟨35, 50, 6961048327676903945798113536817897811535204951134995715384263277495627900530398759548846250⟩, ⟨35, 52, 126390423556169370130034523639609698916457641478654667734624862810099433682257584079841500000⟩, ⟨36, 36, 15837981516182313564751671166337969332667255301664944379956855897421245131482008186863430000⟩, ⟨36, 38, 1402435759615913491703292548865725477245287881026148139930512643524827446906439204442160000⟩, ⟨36, 41, 61063713515374230752329397512163180802347434938141738476266587515328442432451992207316520000⟩, ⟨36, 45, 11112132192805332904301575737672607515661703316490727105292310186093938116443021873041277500⟩, ⟨38, 46, 1402435759615913491703292548865725477245287881026148139930512643524827446906439204442160000⟩, ⟨38, 47, 4216155453987273052344598735233553248627001106050218225090784067126689453949011236067440000⟩, ⟨38, 48, 105514837808997280862624036768608135248533632943519935054245674943091622913302886460529880000⟩, ⟨38, 52, 105514837808997280862624036768608135248533632943519935054245674943091622913302886460529880000⟩, ⟨39, 47, 73429819527352827463640277308733930896902338953565618519805679882962729711789693109577210000⟩, ⟨39, 52, 822981083075101944330811452628716982644556250380492104281883343152192461146451084872770000⟩, ⟨40, 52, 28620037706362007554241160299981945181791802399712923560465330131622891182366469203346340000⟩, ⟨41, 43, 71008772460494531080281193109199167195398422558302838389247331948601688976589569879065960000⟩, ⟨41, 46, 33133592039981822365662705293527484923723126075653312939176708360265927784603475099214580000⟩, ⟨42, 45, 5400085975409961848861566864925399514403068083304723948904155754663274977381157825589408000⟩, ⟨42, 47, 41323537775608475720638977886410135418300863314158278451751103555451077289367738219229900000⟩, ⟨43, 43, 74315191801681705573072274172373143532803429409358437016654065886642979241524532964011131000⟩, ⟨44, 45, 20618801375650576244515931235637823897458708336273278448100222872581986439545738097904177500⟩, ⟨45, 45, 58939758262665561856596201076957504948352741548988982355352967080012670521758009869670728000⟩, ⟨45, 47, 41323537775608475720638977886410135418300863314158278451751103555451077289367738219229900000⟩, ⟨45, 52, 56126877854654721578718647729933286291433463543009729232704610993350574568056128580929280000⟩, ⟨46, 50, 71102932038222967663960250910472735406145197452873300235221018821651341627177705089535735136⟩, ⟨46, 51, 1402435759615913491703292548865725477245287881026148139930512643524827446906439204442160000⟩, ⟨47, 48, 31715578476902257549839533333523256339187136996615060692552900066450668295464704508746615000⟩, ⟨47, 49, 25179677204419805660398917865236032275218253316067257228854081520510500922492734268990085000⟩, ⟨47, 51, 10626052570870750899592880027934034821848793423640700173307426628544562731551704113516260000⟩, ⟨48, 48, 2077494215928443871906587252438916652561802099406091985524008107687814337153113826684008000⟩, ⟨50, 52, 75984966110844742360630778424229479461549770187414694347016851532622326077667865444334208000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 8
  halves := tab [⟨⟨13831, 7⟩, 45511507795027204004310027210069343240003156093686237594339791689415228952389440244042400000, leaf140_low0, leaf140_high0⟩, ⟨⟨13831, 3⟩, 26849757835325200933792723642011891558778647668663554902196444070340279044902966643974121250, leaf140_low1, leaf140_high1⟩, ⟨⟨4803, 2⟩, 59798230652515986663535086028457808506472166517499151385293597453910781374298038052508170000, leaf140_low2, leaf140_high2⟩, ⟨⟨11576, 6⟩, 7919567397627899748718395536244290060979104504225819053168552351823468311212914164362570000, leaf140_low3, leaf140_high3⟩, ⟨⟨7104, 5⟩, 88092430404608066659020029148859250353644126768370398739636391023916796288245325068576340000, leaf140_low4, leaf140_high4⟩, ⟨⟨11576, 2⟩, 57224060563079802538462286026903589556655153618619181033289502472765219780267312879658440000, leaf140_low5, leaf140_high5⟩, ⟨⟨6880, 8⟩, 5556490904575799158508472002781470536923888652790683941326684656094071051421160872367150000, leaf140_low6, leaf140_high6⟩, ⟨⟨7104, 0⟩, 43179918241835810322243067354538098424784532866117388806814383899788264146059335074616843200, leaf140_low7, leaf140_high7⟩] }

def tree140 : ProofTree 39 := .leaf leaf140_data

theorem checked140 : CheckTree geSystem139 graph tree140 := by decide +kernel

def normal141 : IVec := tab [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta141 : ℤ := 20

def geSystem141 : LinearSystem 40 := leSystem139.append normal141 beta141

def leSystem141 : LinearSystem 40 := leSystem139.append (fun i => -normal141 i) (-beta141)

def leaf142_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf142_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf142_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf142_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf142_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf142_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf142_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf142_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf142_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf142_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf142_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf142_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf142_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf142_high6 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf142_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf142_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [7], coeff := tab [1] }

def leaf142_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf142_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf142_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf142_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf142_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf142_high10 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf142_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf142_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf142_low12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf142_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf142_low13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf142_high13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf142_low14 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf142_high14 : Dual 40 := { den := 2, massCoeff := 3, terms := 8, row := tab [3, 7, 8, 27, 28, 29, 30, 39], coeff := tab [1, 1, 3, 3, 1, 2, 1, 1] }

def leaf142_data : Leaf 40 := {
  den := 39369062958464054247329493147901345096922472523292935344001633925199939776003188800437410332247626628000068080077335222885
  productCount := 81
  products := tab [⟨0, 44, 1396803487684901288008580505819689691915955754609203735040869417853484296953260333883608107105207150779379069906502756000⟩, ⟨2, 50, 1190599747007403539622009145305537472612054580261653273259522431660508008491746319540127430003430378296491344308746188750⟩, ⟨4, 14, 595299873503701769811004572652768736306027290130826636629761215830254004245873159770063715001715189148245672154373094375⟩, ⟨5, 37, 3620739265165174702187277552770276997884811234757718624447956990790712437568682071582480792314404507952438616681934869000⟩, ⟨5, 53, 1953039515369498861165851033134792888058486051242092331975237492770866400700821116683404856458194583997586497609334044000⟩, ⟨7, 27, 5788417004316088266214663596270278725523635077826645413653009493865548703789076970514794761405063059732710116781615576000⟩, ⟨10, 27, 595299873503701769811004572652768736306027290130826636629761215830254004245873159770063715001715189148245672154373094375⟩, ⟨11, 19, 535114863638796775348558673462890110667838641122130765664344580288062628541533103099459215141994857403937598374105730400⟩, ⟨11, 40, 2789096155750676847768470470092681425396013781481249884097148279508430749774670397236963367361351164125622593316183624000⟩, ⟨12, 19, 2260803532799272939131746474729353268125649251813019232021778304555082137840960932048210290847437961903198877430627746400⟩, ⟨12, 22, 1130450429784474372035612178913489095926618281450265546512245684592848552715259426825948707572129317986381461163060884000⟩, ⟨12, 36, 5103410273592228505639031793210896425813646299590691561428471460154671364794250890670768440706062065981997465975267614000⟩, ⟨12, 46, 4046656329433758093321541884810830266959252640740652890669763581894669728281354738097826842232332937336646074314883678000⟩, ⟨12, 49, 5096721662486603042328888894399348724076013735633167719277189059813708492756512685047346725842751368647813983057868836000⟩, ⟨13, 19, 7170175972626185298646693990008974390113742877931718234495657865963916103025406794358704076195621137952082412603260607000⟩, ⟨14, 19, 3244051233351606958823590330403206069831258380236838379550666206469485910421458130474341107346071134516096049436974356000⟩, ⟨14, 21, 2648689997827683470816587929372889888102495327179441491907830535021297326944329426874999085871036144336659235289916088000⟩, ⟨14, 35, 9009586989836884482909406236875190638795242427056283299450699566074523847893159388919466377390729742005071809359943420000⟩, ⟨14, 42, 2648689997827683470816587929372889888102495327179441491907830535021297326944329426874999085871036144336659235289916088000⟩, ⟨14, 53, 5792353218933626407117985162424260775846588981866263388757332098145476282461280658891873544629129227999389468388196769000⟩, ⟨15, 15, 712349185181751695600140574272070671188877046815174937921258294455502982161527351618701092016527705229263819996547780000⟩, ⟨15, 44, 2414642118019637258668067614159212708899256649177767207350156782290324508599794135700226439374068223218910801044298048224⟩, ⟨16, 16, 14032573651857556173921185015561503043538512597460119371169658442066027062461136819609581115604787349743993032328034288000⟩, ⟨16, 19, 862885807511484428350709093803173094305868963375021038957768951384273201405525003823785505434449633074059845519105913600⟩, ⟨16, 22, 41342321207143317181719534744865632143652313698695817081329860856895667107913876973180176662521662014228523624811578080000⟩, ⟨16, 27, 14032573651857556173921185015561503043538512597460119371169658442066027062461136819609581115604787349743993032328034288000⟩, ⟨16, 45, 6287314405291235886051668593000545745917110515785717663525310894834475724047160265734690842302692242482725236333709226800⟩, ⟨16, 53, 17407027485723669601878586600456056403985388618084424936206439254293796426080980901001003571664478522576140117122252818000⟩, ⟨17, 17, 4468020863573251141981923827522051260531861642529384903275706735687570953209282976170002837962909034212443177614321172000⟩, ⟨17, 21, 2722335875426857455135714527989399157234938983520262519850142070690409800976872435600972222929829460728998648263402633000⟩, ⟨17, 25, 2260803532799272939131746474729353268125649251813019232021778304555082137840960932048210290847437961903198877430627746400⟩, ⟨17, 27, 3192094456841471111635224519305657223867994982755567694793097978938443093037330672929206515036224149378701117714260052000⟩, ⟨17, 41, 2187175831539526502416727911376098468205848414110296383469344911494859156340393238858900760302598028277998913989400406000⟩, ⟨17, 44, 14182108549772087636723204141133438488576869716757290233864383847166665687428234054074556508909477741255235063341796316800⟩, ⟨17, 45, 5084406376161790281684384078341119898838713967398579981477316014636153631208354898863937549423812004124921646027492413000⟩, ⟨17, 46, 3043340055069801679349591797737137013325900918317945296735305584086596786618376118543799413184207124873662962557619643875⟩, ⟨17, 49, 13457525656129260518618067988437043648450977348588690191541516516903901015923499028900942609118234344906907860588454672000⟩, ⟨18, 27, 2596910617922920649307460580789562825046521863719349267971517704941125647369860046138536522786725891095249370172111300000⟩, ⟨19, 27, 3459714497162523740186460514358555758798342036865377915669691041819140847302076577831352111751382335639743736674142460400⟩, ⟨19, 38, 6287314405291235886051668593000545745917110515785717663525310894834475724047160265734690842302692242482725236333709226800⟩, ⟨19, 43, 1652134865584616743893086180752876836781899825602250492323824508375850621677799601103243358345258285434148616708472364000⟩, ⟨20, 43, 4531403359535956703000654870242772116810849618251743932805548802906983806483475749357089009201369938206371562035061876000⟩, ⟨20, 45, 8201909368273224384062729667660369255771931552913611438010043418105721836276474645720877851134742606042495927460251522500⟩, ⟨20, 53, 1190599747007403539622009145305537472612054580261653273259522431660508008491746319540127430003430378296491344308746188750⟩, ⟨21, 21, 4504695872348393082450662492083311267055668724174722467979771164556754019256495252381621589753145879456951279348848512000⟩, ⟨21, 27, 1227336078130094008550394079765004895827742275543907323097905777673374202838494047704994671248939900760315937346570012000⟩, ⟨22, 22, 15852008320332348045038670183368053118189176579331505898539288808082006729439547327509464226046352682014854514235103860000⟩, ⟨22, 25, 207424472959491449122766609087301224592756962349764672826386767159681058030174279765333054190973469488956693634400460000⟩, ⟨22, 27, 17980677849717884162236836064137447316070403021694896692348213634589855797796080180049596455426141877119130024117872586000⟩, ⟨22, 33, 3805826903430755031058108717969150932860874791470118304210890178970646437455893713159419153265530403663113040454166120000⟩, ⟨22, 45, 3043340055069801679349591797737137013325900918317945296735305584086596786618376118543799413184207124873662962557619643875⟩, ⟨22, 47, 1531713042907807203585216392193986939879174599156106615552664259785043320844060880210334286394879376270396715790684196000⟩, ⟨23, 45, 607548842094312917337979975382249574501624559475082328741484697637460876761220344127472433417388341188333031663722335000⟩, ⟨25, 41, 675601894921725815099082880581072537760932895466206995205819489042093779961619128383872621747136364429085467971764868000⟩, ⟨25, 44, 4369977311415973951828622366929444739475285131392372174171751133166728594368105691240083719084590860499441830150822011188⟩, ⟨25, 45, 2868324876218979041740794603776083419732812634504645828606940898217543865029258561817815568511121414227432861488956532440⟩, ⟨25, 53, 3143729389313570034186205965982844235627570816350180305478051039863618197688280208187854901172038934994175343203437930000⟩, ⟨27, 40, 2001821947510753070008530630751005377679929056982305164531264834249532109192902286413231204344750737745965107719112236000⟩, ⟨27, 41, 595299873503701769811004572652768736306027290130826636629761215830254004245873159770063715001715189148245672154373094375⟩, ⟨27, 45, 9479441795220851039276187099765993591463596467607067966142483360649378048562856410814728871265407583389207274686779179000⟩, ⟨27, 51, 595299873503701769811004572652768736306027290130826636629761215830254004245873159770063715001715189148245672154373094375⟩, ⟨32, 53, 1190599747007403539622009145305537472612054580261653273259522431660508008491746319540127430003430378296491344308746188750⟩, ⟨33, 33, 2260803532799272939131746474729353268125649251813019232021778304555082137840960932048210290847437961903198877430627746400⟩, ⟨33, 41, 5330829759920811836381794207265716427021275472706138627713649082179044884560838084681172364629200811148984313936051140000⟩, ⟨33, 46, 16099417976486823945624162151778704188649234718296408430898064606261128222959183222116032400577886517427744583385895772000⟩, ⟨33, 53, 3143729389313570034186205965982844235627570816350180305478051039863618197688280208187854901172038934994175343203437930000⟩, ⟨35, 43, 608560219477109633252692427184312772366431068848762608480174446242327042311120116400692958276822756976280316139738044000⟩, ⟨37, 42, 4981900505173365922171435798134446510913321387695675095680174520627179189442006821845273954022584397744330859642523147000⟩, ⟨41, 42, 1056890334703663813248351742409926776582691851113700265837535796158589659439653108710341306991859449906147126223065968000⟩, ⟨41, 43, 1718994423510298784647012991049585377567535814284769681576545840983180039807465612649487498512585031809545472336717252000⟩, ⟨41, 44, 8026333326750555972171478573857242085159076749028610581538880409155446445285846748106057835972836801020179500878533600000⟩, ⟨42, 42, 616427426425545047653983858112261572458850805646952007867143137895210826943534628905953241421400279368538316051292390000⟩, ⟨42, 43, 4476915594218069487947956545442752550395558418565741483631273406178222845217264472506026644183278027401390508587916892000⟩, ⟨42, 44, 1261832210503572982163496871947749116272604854294401759693852833554726436350226868572442746328421939391153219609269465000⟩, ⟨43, 43, 7502425776865772040365304420531598141883457390287771368202394432259724426843084732538644494773817387564909482325905543600⟩, ⟨43, 44, 9422058582160162483444645856422428682136205415391995881147717292889089893718053570544972488764225663390840265432990063600⟩, ⟨43, 46, 10808768738630205120159621301509937520231707793979941646563936977447540439950720895843786122056526528524138921639000804000⟩, ⟨44, 51, 3091208508575864123415642114744885835064265758609218888636674141579400940961089110920579741227671879966238465105019240480⟩, ⟨45, 53, 4334219996445300224972598429882910725985901444475449714030995420943941080454357243977271231425331872550896930474408144000⟩, ⟨46, 50, 3839306996851201893498454614680027393776216555016751668172635200012463510799169619286202656927866290960718754804534266400⟩, ⟨53, 53, 170613932687807051109430562967582979101647980298961364690999819748244701252988421666133103728913388988099590257027984000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨12935, 10⟩, 9642785338375277316398074068735839530434568177074110744687483478043213510216936407806978014171927117914826293095160573750, leaf142_low0, leaf142_high0⟩, ⟨⟨9863, 12⟩, 595299873503701769811004572652768736306027290130826636629761215830254004245873159770063715001715189148245672154373094375, leaf142_low1, leaf142_high1⟩, ⟨⟨13447, 9⟩, 2184968792355329200194309417015476774494238072622798607098538307144208440743682448506873615236702369319090741523215340000, leaf142_low2, leaf142_high2⟩, ⟨⟨4801, 1⟩, 4034907097715671146478883116155027920848270866440663899226024287677192587099407732009099499240517592430861832542671320000, leaf142_low3, leaf142_high3⟩, ⟨⟨4739, 6⟩, 1379512519084229653815402510140180705013931344748812274209775496737997419362943444455479185743417624304721686990619124000, leaf142_low4, leaf142_high4⟩, ⟨⟨2544, 3⟩, 5033185713910574122899440412518727473244281639476233709069560794578362401806088819370570225985313150888424821334627204000, leaf142_low5, leaf142_high5⟩, ⟨⟨7104, 5⟩, 2946337507260987959384598631582770065557297734620837966892898177549203818347574892088635346781822376157717246716043901760, leaf142_low6, leaf142_high6⟩, ⟨⟨11580, 6⟩, 958099147444305857253345412505459063506101738924421867094978523176951577334951020562084846327244269024433152588277169000, leaf142_low7, leaf142_high7⟩, ⟨⟨11580, 1⟩, 4014815909949267826353993700334208147117584760147667334039619426579604478761817726124557560007508709441806225679173348000, leaf142_low8, leaf142_high8⟩, ⟨⟨7104, 0⟩, 2318184333124127582256917705052433300311579435869187232834513794518409095654183290729636947975545524388051640817191902400, leaf142_low9, leaf142_high9⟩, ⟨⟨11326, 8⟩, 532015742806911851939204086550942870644665830459261282465516329823073848839555112154867752506037358229783519619043342000, leaf142_low10, leaf142_high10⟩, ⟨⟨9247, 5⟩, 2138679693367918375977332614006340187314366187633349678736100013235549640678743721367572583799214479979151931417573346000, leaf142_low11, leaf142_high11⟩, ⟨⟨11326, 0⟩, 1224116463389223458724708299446201549908589182621409610808319418870743640158414671297158098544483149226803805422352484000, leaf142_low12, leaf142_high12⟩, ⟨⟨9278, 0⟩, 2265851221163250477323804454950778269220447277927213519565364512627767759086450549609220931536504432172890961255206176000, leaf142_low13, leaf142_high13⟩, ⟨⟨9247, 8⟩, 100303605013277648518474146254190503000522984596140980643180148807407553666565804584612009389673285373258548921806897600, leaf142_low14, leaf142_high14⟩] }

def tree142 : ProofTree 40 := .leaf leaf142_data

theorem checked142 : CheckTree geSystem141 graph tree142 := by decide +kernel

def leaf143_low0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf143_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf143_low1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf143_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf143_low2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf143_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf143_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf143_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf143_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf143_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf143_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf143_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf143_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf143_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf143_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf143_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf143_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf143_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf143_low9 : Dual 40 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf143_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf143_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf143_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf143_low11 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf143_high11 : Dual 40 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 33], coeff := tab [1, 1] }

def leaf143_low12 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf143_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 30, 32], coeff := tab [1, 1, 1] }

def leaf143_low13 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf143_high13 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [39], coeff := tab [1] }

def leaf143_low14 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf143_high14 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf143_low15 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf143_high15 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf143_low16 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf143_high16 : Dual 40 := { den := 5, massCoeff := 3, terms := 8, row := tab [3, 7, 19, 21, 28, 29, 30, 33], coeff := tab [4, 1, 3, 3, 1, 2, 1, 1] }

def leaf143_low17 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf143_high17 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf143_data : Leaf 40 := {
  den := 4751995566016469668097097107619456973956467075780174285365753645289417928038059116445674823837984230354088
  productCount := 83
  products := tab [⟨1, 43, 154536102797120405478648098646510093191855176909378987765659672065345380840917300586043171551852267488000⟩, ⟨4, 14, 754199642646656718081004829937143737278451916387088517150440613750654801223888568259687387465463244408000⟩, ⟨4, 25, 409506800230789440729774853864001611402474400571352577993022757573518459822610297423697883681389491584000⟩, ⟨4, 36, 472152371767163546546542628316620981843384446759184359255176546141956680405783387127069401544240942253000⟩, ⟨4, 42, 49796251687245759400118268313864217903513213816981777120596174269559271296418336753212264485832635594000⟩, ⟨5, 42, 298806369150821554812416430090843298854231130606218093484006252325132828167554597938429317001629156152000⟩, ⟨5, 44, 416840803597495830567406055559665382951714621926614374894213589123628987794579560791300660106969932040000⟩, ⟨5, 47, 51341976529535500859802954742402963134268811776315287952156439668768708460652896683298256575000138088000⟩, ⟨7, 43, 168256985314783188261221199679770511873857339880678463342492652605482001296481578079063635549615974714000⟩, ⟨7, 47, 225119791355846357929503332168371294356209214972519647986123178307344017713159136641563404902260589456000⟩, ⟨10, 25, 168771948004846258591553528377542654495877351918789038802895801678468207266884155135034939852411355392000⟩, ⟨10, 53, 14532064712573249139047183588318609680885463883680134170623959987796239941462406706485711086298034328000⟩, ⟨12, 22, 397288661669795700403983751976410720038018561484453961218393798624019028757960845236268967906512710472000⟩, ⟨12, 45, 495693537357262845256486077704653237740775181300094285731774956133374651884908252030256833122190121792000⟩, ⟨12, 46, 494383549359887135694696809373404378103291348179422452708385620143832019996117808280117149362893841758000⟩, ⟨13, 22, 236076185883581773273271314158310490921692223379592179627588273070978340202891693563534700772120471126500⟩, ⟨13, 53, 14532064712573249139047183588318609680885463883680134170623959987796239941462406706485711086298034328000⟩, ⟨14, 15, 851880266669126235201047643788886888720101662712951670058198942260216411885556619480562983179585624527600⟩, ⟨14, 27, 218289071000526085123991439695909575100509211906446114343895596848486982300907035015091017059551038616000⟩, ⟨14, 35, 472753240718120485713840281193912094695838264181607932555838808110709239673715275463478553109311353456000⟩, ⟨14, 42, 317119333292978627824991219618900135624742246246293888443282410977369515082549708331015790358426872464000⟩, ⟨15, 15, 150288687321145334093128026658108272106386265797035363478425803066561415177744498273249063297603315859000⟩, ⟨15, 21, 407779046997550269033332010873585700713633869276035801526948076316593575016436526861054993582905368300000⟩, ⟨15, 27, 619824151436276408930664656527850265084723481299574418320961076001222234024983520828803590246016159816000⟩, ⟨15, 43, 153106920462182836096238166946616950921882769247030912401478451947795945636242946075850051528550531124000⟩, ⟨15, 53, 11954679650343276650235041593409271360124645760914223581871785952224831348070960988731641572879137673600⟩, ⟨16, 16, 99592503374491518800236536627728435807026427633963554241192348539118542592836673506424528971665271188000⟩, ⟨16, 17, 49796251687245759400118268313864217903513213816981777120596174269559271296418336753212264485832635594000⟩, ⟨16, 22, 1397361195383025297877926765102733259586775058881484321397641687285736328872705379619417560286084098464000⟩, ⟨16, 45, 113569456678261128177232895137388077921184134728685124027781966546135897806674129392950594942351807899200⟩, ⟨16, 47, 1585582223062939551102191250616835397556411871500815120213841309650421205877538004685306178254588432876000⟩, ⟨17, 17, 862439614558568897522515365433182680544569170894800462671753933073816033160564009550654995562665914679875⟩, ⟨17, 25, 709616733621689606516912677487257340905442090674246716477996975099236577574088582891884645887560553720000⟩, ⟨17, 36, 543705395996733692044442681164780934284845159034714402035930768422124766688582035814739991443873824400000⟩, ⟨17, 41, 486371925193426670354998268976671807825818056787402332864119756272051748414256317404621351128962426928000⟩, ⟨17, 44, 747891127035700751695999726803176873528379019001504241638286366926414237181073739821679876850519902280000⟩, ⟨17, 45, 613438084421478409565924475218169383565668754522548500071593598248482368583513993644506825982875387260320⟩, ⟨17, 49, 588038297516467362318835699782832302772686379694468037894245123385774939972420263350403406130835843928000⟩, ⟨19, 27, 409506800230789440729774853864001611402474400571352577993022757573518459822610297423697883681389491584000⟩, ⟨19, 38, 1367817068678234457425155751543676184653467533587481015781905831903441621487722112135027277730662625632000⟩, ⟨19, 53, 112758969922305651794166112656478974778124836710996024123926252244290146528838810003884042971309154497600⟩, ⟨20, 20, 236076185883581773273271314158310490921692223379592179627588273070978340202891693563534700772120471126500⟩, ⟨20, 43, 236076185883581773273271314158310490921692223379592179627588273070978340202891693563534700772120471126500⟩, ⟨20, 47, 14532064712573249139047183588318609680885463883680134170623959987796239941462406706485711086298034328000⟩, ⟨22, 22, 814224931576556109811429494641213445222078901086787074387161078666302767296236353309329383937159583648000⟩, ⟨22, 27, 635226808155772566479070204976271565588114210483539849453187186715905562891071371817694167895660091808000⟩, ⟨22, 33, 213431301815573822890259692384314798457179111570351032640683206267263666669985518841093970749618950672000⟩, ⟨22, 42, 283700606627549401102592778112249872576092339699307693957852830806529579752728775702735971654892968672000⟩, ⟨22, 44, 728867289188954666057355660917009108016295204861536584507056080112548367788638029122759777418926410154000⟩, ⟨22, 47, 921813662812747922454777962866231446870363192489141503337489479947682390151441657292762031207984935425600⟩, ⟨25, 25, 45868582635245680197571708816411055652987902412774168665965587992368440741874584874718412405593216460000⟩, ⟨25, 34, 866413401839895696152521177227036034229167908796459542984818446654952332348867717966884660638446899012000⟩, ⟨25, 45, 684875910123601797007644982637942458463903624939293241234173546653235210544974400324509510286618003640000⟩, ⟨25, 46, 366124057349196979914100471271667572313287706449828869891033187750320677562109046011235507561049673856000⟩, ⟨26, 45, 551998276279108115024110443271435673787573605399789338875064661960684447473428085047873904444684425156000⟩, ⟨27, 38, 236076185883581773273271314158310490921692223379592179627588273070978340202891693563534700772120471126500⟩, ⟨27, 39, 99592503374491518800236536627728435807026427633963554241192348539118542592836673506424528971665271188000⟩, ⟨27, 41, 359712024140309150999602197745910446005344171750217823115883121132183421339864274372094513861233813864000⟩, ⟨27, 45, 113569456678261128177232895137388077921184134728685124027781966546135897806674129392950594942351807899200⟩, ⟨27, 46, 218289071000526085123991439695909575100509211906446114343895596848486982300907035015091017059551038616000⟩, ⟨27, 47, 562577588331330644881652807478258720870349356242518846519696828847456956323263800181307036990716598456000⟩, ⟨28, 47, 472009264315231520357937917409575459138344234976230720350011521858648877991284989910793606531865549891200⟩, ⟨30, 33, 236076185883581773273271314158310490921692223379592179627588273070978340202891693563534700772120471126500⟩, ⟨33, 33, 278219271721981994641008725607739190026320063815187580432906025527480706139239285305669058853598198200000⟩, ⟨33, 41, 481513446547672093981020217668091872599040445328517668274810846971049166299585758429020729299645997908000⟩, ⟨33, 42, 61448083978596368126746927155778259038571724439181946643888382534603928373166469737338286964044705499000⟩, ⟨33, 43, 803598023233627780952717026949778350782280199234823291573691656901717774339537001482882950336712473512000⟩, ⟨33, 46, 789821709453826577863571309119508831378564765776884435067415144007051958466817371092747432076310884967000⟩, ⟨35, 43, 179467419873995741830498961851796820049161861854118701309134323593128933661311594153495949228321044632000⟩, ⟨35, 50, 324107312887441091129240896960734809292045310850061648363083625164129580078593857096706390887585848864000⟩, ⟨36, 50, 389852441147281022912044067040059553279452832657751537317914172710303119848677735569336182778536402072000⟩, ⟨37, 42, 454849965033841797989421418812209178576027139089696088675499563749007751920936689508290795864834696624000⟩, ⟨37, 47, 123428186000297466713465689178706113393494719219828672046598309506736895087226155662878637018687200656000⟩, ⟨39, 44, 333952874218546774857804344511741137447721599179455802190594619673469583078744961491095021933625450162000⟩, ⟨41, 44, 1556083246557347871466166922824935883318427183350718155442099539309970062806725637949551450989631367448000⟩, ⟨41, 47, 359234952490255690587135881833780591302419312105986764995039774817684504335434746156746908405184432148000⟩, ⟨42, 52, 89099721768964733783783044375878475605929000436813822633638154675175696141091381119140516097864822973550⟩, ⟨43, 43, 757469024302915447971125608863054070546317387909697892689239898055989569373855883083701390259777241628000⟩, ⟨43, 44, 1573937942218608066275786547564019068199267845458778214283103628265537517723406125730707952797555673550400⟩, ⟨43, 46, 1015780611813258881466224387970703014278895729795617044275383384994632014974604443225582296545682502696000⟩, ⟨43, 47, 355240494160119415302623622213686663304245635544393138994353639441653913108576687452261212611205361368000⟩, ⟨44, 49, 23730262976336841290728734249089564872157536529155574900344743650483747619766327056283782897475441824000⟩, ⟨53, 53, 434772318102171413647994309635105242122029151409171782995601910453505804605004492138342165228746487704000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 18
  halves := tab [⟨⟨13831, 7⟩, 335262756758476707898079348980810623956869858494350580052953383644832885275272272513739365276219374788000, leaf143_low0, leaf143_high0⟩, ⟨⟨12935, 10⟩, 88504021623422467177778764232009183027856886775822708251178300727968217752373482678038334996923988436000, leaf143_low1, leaf143_high1⟩, ⟨⟨5767, 13⟩, 109295658703263406774773867767744263409939573869158289097262803068215520599738760839479033080047516180888, leaf143_low2, leaf143_high2⟩, ⟨⟨9863, 12⟩, 183062028674598489957050235635833786156643853224914434945516593875160338781054523005617753780524836928000, leaf143_low3, leaf143_high3⟩, ⟨⟨7104, 5⟩, 877172220732451097710865712421703558667251796702715000780600345651809956659219589401918403531681510280000, leaf143_low4, leaf143_high4⟩, ⟨⟨7104, 0⟩, 73755867244080193523900228899470726296112698070385425979064843485733022674074166188793331877020400392000, leaf143_low5, leaf143_high5⟩, ⟨⟨4803, 2⟩, 58884574485891604318072230896904403539647418710822848498067347162445730617821647992823141576449284080000, leaf143_low6, leaf143_high6⟩, ⟨⟨3384, 6⟩, 290368070943120479859410469724758682742392982230431259033243026595167172696388676424304384619755318112000, leaf143_low7, leaf143_high7⟩, ⟨⟨2544, 3⟩, 493776235866416357320279148530245598694037258936526534211108566375459276282591467381793806632885987398000, leaf143_low8, leaf143_high8⟩, ⟨⟨13831, 3⟩, 280751858528028920456559264554190382653255493717750338276671647116527357643701507246307096675985437816000, leaf143_low9, leaf143_high9⟩, ⟨⟨4803, 11⟩, 254895755763066415933172438572117222678519745821791778670944401625023702881283133725255116295296556144000, leaf143_low10, leaf143_high10⟩, ⟨⟨4803, 8⟩, 198500645966301179062605263419678629198019038947838389664814116744695221782684595910996592825622896751200, leaf143_low11, leaf143_high11⟩, ⟨⟨11576, 6⟩, 118029869010003679022433982470566159189999539815505711768102379123342894816132571100949279784068591988000, leaf143_low12, leaf143_high12⟩, ⟨⟨11576, 2⟩, 609228866796340060060055004279510944314044447431205624845389091796073136007462435002670195540956054520000, leaf143_low13, leaf143_high13⟩, ⟨⟨4801, 8⟩, 269343288478381921289708528207783785907261755706427749931645703741421807498036023895917349607580571472000, leaf143_low14, leaf143_high14⟩, ⟨⟨9278, 0⟩, 110768884872061829101828182596274717148008081351128295426434380326558752001356806364121853734719282640000, leaf143_low15, leaf143_high15⟩, ⟨⟨9247, 8⟩, 318464182932436367794861866888816627658511013387823387074238870849511029571312163789832068050187015096000, leaf143_low16, leaf143_high16⟩, ⟨⟨11326, 0⟩, 81930778638128490835662569541037678718095632585575928858517843379471904497555292983117715952059607332000, leaf143_low17, leaf143_high17⟩] }

def tree143 : ProofTree 40 := .leaf leaf143_data

theorem checked143 : CheckTree leSystem141 graph tree143 := by decide +kernel

def tree141 : ProofTree 39 := .split normal141 beta141 tree142 tree143

theorem checked141 : CheckTree leSystem139 graph tree141 := ⟨checked142, checked143⟩

def tree139 : ProofTree 38 := .split normal139 beta139 tree140 tree141

theorem checked139 : CheckTree leSystem137 graph tree139 := ⟨checked140, checked141⟩

def tree137 : ProofTree 37 := .split normal137 beta137 tree138 tree139

theorem checked137 : CheckTree leSystem135 graph tree137 := ⟨checked138, checked139⟩

def tree135 : ProofTree 36 := .split normal135 beta135 tree136 tree137

theorem checked135 : CheckTree leSystem133 graph tree135 := ⟨checked136, checked137⟩

def tree133 : ProofTree 35 := .split normal133 beta133 tree134 tree135

theorem checked133 : CheckTree leSystem131 graph tree133 := ⟨checked134, checked135⟩

def tree131 : ProofTree 34 := .split normal131 beta131 tree132 tree133

theorem checked131 : CheckTree geSystem130 graph tree131 := ⟨checked132, checked133⟩

def normal144 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]

def beta144 : ℤ := 20

def geSystem144 : LinearSystem 35 := leSystem130.append normal144 beta144

def leSystem144 : LinearSystem 35 := leSystem130.append (fun i => -normal144 i) (-beta144)

def leaf145_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf145_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf145_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf145_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 2, row := tab [21, 25], coeff := tab [1, 1] }

def leaf145_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf145_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf145_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf145_low4 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf145_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf145_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 30], coeff := tab [1, 1, 1] }

def leaf145_high5 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf145_low6 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf145_high6 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf145_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf145_low8 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf145_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf145_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf145_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low10 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf145_high10 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low11 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 30, 32], coeff := tab [1, 1, 1] }

def leaf145_low12 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_high12 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf145_low13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf145_high13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf145_low14 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf145_high14 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_low15 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf145_high15 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf145_low16 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf145_high16 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf145_low17 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf145_high17 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf145_data : Leaf 35 := {
  den := 207671347513636807268479268129157635888607034809942136847106222276718691955533764833737356468633014268915857522072402316759870291595
  productCount := 79
  products := tab [⟨0, 48, 5221340008788953863359293019314257891508549858960251828560563944289679363676277897879043073982000958166518831020517634158277042368⟩, ⟨1, 45, 3793003327264702889530412114487318933225389063171623370685341179953067200678076513610761884378788574840767104311293424564958416000⟩, ⟨4, 14, 11989485190512365587902912149470128229288423435793309494429399530423543300182580090817024289756154408544875757010126029119137346000⟩, ⟨5, 19, 12698105406435209163931112148882387460530347080273918749249779134925682297301891818814117493181473088766287834560610343639121932800⟩, ⟨6, 48, 33862494762793283450541474542898019527821672243672787346775703995071850358133476761694746906213627451427846752383102944265032248000⟩, ⟨7, 28, 11939782547632011354517703842934414629639674402139832910186094515129470264146799374466730941997295452219498913571278890879016944000⟩, ⟨8, 48, 7152707192918799651037545233117590525628819214993560719116731214779463693586384240649456251540941715471825452159930482029786680000⟩, ⟨9, 46, 7207529099097352996157572694774167864436964900950850483124422719390210125366583570331946660988760936139939226413650845811070656000⟩, ⟨9, 48, 19007765649233260074480784479464627973776001954889764247973364458145954588643926463186717598869523483141590068838664077404929931000⟩, ⟨10, 33, 519167330419356208004475158170451778985225128021615948862556074006076073092811722800473032924346686181329997402608287487328683190⟩, ⟨10, 43, 58999606607431760347062718396867093870613488529038774498023250041759418714344848385764023994778076291774210675289380631471389032000⟩, ⟨10, 45, 14216125557791767306431266076076800391004822297504651485632407932515371665897126369301543451888150869931720734245918207706718304800⟩, ⟨10, 48, 1837760461661437904440620028921953199947699568218109553495773713295844506523227337346807196192377650199398220894188628273729852000⟩, ⟨11, 38, 9124759140703836383108957325420061570043350734925371222432803724955276436176690885584071487761244787429436317985236567959110189400⟩, ⟨11, 42, 17170588775179955709352376526074224203567508134256252910898890435146353743475208304789435722302885720817778385234470662607438508000⟩, ⟨14, 19, 20787480697471720040219225552370441601010015136000638593095338298541584508220689601620541858832700147400600496600932431925072400000⟩, ⟨14, 23, 5251347709988890379815380910229857074793081754701402701138498219831574072662923173154209988200288319995062042693049344699416565600⟩, ⟨14, 35, 24518286443702170847437518138348505067296549431461805835329817435279837306801350209069281213496884752802497743622468199970572236000⟩, ⟨14, 38, 7846357638579690801075191307361991621942949038110064718325784493794600600898917724944176820015315156392896686185515679909249620000⟩, ⟨14, 47, 739028228354955456234128339032671571509217264087709535747410781503311136075176829609214281742842257909366544345349875426802396000⟩, ⟨15, 15, 22671062463727345327706338784735885545206337468192836194871444279741313235493961694343800564381951361630130890943593340058021100000⟩, ⟨15, 17, 1437141399084723067140415662755575858782630112170563180242369755034120617557956326091274831624489096695723176200991799272882168000⟩, ⟨15, 36, 13098016067548356010692760857199597272465496617432426787173337370651766645678261165261171125660018125429281724908123631419889464000⟩, ⟨15, 38, 9424107132409707503484800277972544448354167639938571519060985460077880095039694157804372720830928501184596387211041847419904784000⟩, ⟨15, 41, 2815088757226957540795902838880447602422492873527010358795924488875490698730574513620917383948490894830986430128845771568414132000⟩, ⟨15, 46, 1676987339174232704186729986014918263209340924968880588519696605134027692359014986165727158840419982281550462673297294710079192000⟩, ⟨16, 16, 48357696935687585859829242153852744593183102240098286422888792094581188092214019011665388050407047156824643936521511870419298456000⟩, ⟨16, 22, 42717113680105640906440087363714991480320877943785996288071528270140583957078932334512279288942527834498527667327373344682310488000⟩, ⟨16, 45, 29050674663902773606370631801450416485293471644488236701380186873345458953390120445228654957078197084682071985807152261586042163200⟩, ⟨17, 17, 18878812015249316654708187569834610144917277382604216322274766327493675385193153556380837560885334042957454451003937726811952116000⟩, ⟨17, 36, 34481525565929775612781620992094924646709084657615441297737806663075214842119330403227422411454736210794951138350512976686499308000⟩, ⟨17, 45, 17340397756461394472584079729636819982202690392673691652149760218311595197868560560337731079565704206458909369986514229959066682000⟩, ⟨17, 46, 43615683585365968694142899466894322895777720782303778901732353100781458715114263975107490570880073906832601407807200303813520810000⟩, ⟨17, 47, 10002805109650423274641196764750065689348840162929563831487991373520209156971450994270894037495265995535572724825123025933872011200⟩, ⟨18, 46, 2235983118898976938915639981353224350945787899958507451359595473512036923145353314887636211787226643042067283564396392946772256000⟩, ⟨18, 48, 13786108247173631656177844031501986122684587171912246481914028519444801940926085789854499925915212320094326590669893408514945012000⟩, ⟨19, 19, 12229274894322612899660970392459530793874191904509175684317987521032014166186231692633364775551277496715773272150328549701520092920⟩, ⟨19, 38, 36837184025605772435172303754003010044179874228919637865351489068480916389572947966340617688822939143986485292882164796818757189000⟩, ⟨19, 45, 6459313597752487813430484082991623999816175776318705429083123782346203086691281154593754686461545084682177261618765629702378640000⟩, ⟨20, 43, 32095912750592748171412793811151778352822515591100924576559249611020465521807398216119315443838833004454792060509253392256553188000⟩, ⟨20, 45, 39472067360288961960213528393107210229077306459932785974766670885361644416771324225590346748207984588232058936629141181718759440000⟩, ⟨20, 46, 34750716471618197793847933974312498109494907762737196577090446889116382311857558864870372365097399155685798213239103114071194116750⟩, ⟨20, 48, 15807806098274453882930839018328667305910921520574750476315575975993140077487072268794382232941525794050923799954287794191863972000⟩, ⟨21, 48, 14335981510593662548447045787744230583418445349709316142161311708254566120906043627626474281934622498103786910525672632786196380000⟩, ⟨22, 22, 22561345716989306816984599466172719284296203094272693086372807166683799719588855114292161430786423893312118405644211999449345244800⟩, ⟨22, 25, 57492515826869040695483645200737380775452138282107350900292605808787421936769603670505844218829800092634157230264975034396302864000⟩, ⟨22, 33, 39935948493796631384959627551573213768094240617047380681735082615852005622523978676959464071103591244717692107892945191332975630000⟩, ⟨22, 39, 18089454021580355679598437566914696131889377282983134106709270871291849236683335289215088255203717288548083533191926393286713700000⟩, ⟨22, 45, 18798391090796710406977801254308158131520398671709203686184138994895193274926090069452697677771871491123769874002855989956523140000⟩, ⟨23, 46, 6389751759007461021593540408251714202895078498727580909077613218536320899603836588313514251376574599154830737262871230613276100800⟩, ⟨25, 28, 12698105406435209163931112148882387460530347080273918749249779134925682297301891818814117493181473088766287834560610343639121932800⟩, ⟨25, 41, 29709575555789748319331237375072096022853923511063571640111590362197416899530844252743832519948162966446051874484520497829791697000⟩, ⟨27, 45, 22591381742097508632830718179802085780110214775836007816613318701519628285210217226464098503820943666467916204967055187733130984000⟩, ⟨28, 28, 1267807888691956551903480239732482976764896527525313672436034368757206527699173926252681399082653690308498162155331593375650020000⟩, ⟨28, 42, 3793003327264702889530412114487318933225389063171623370685341179953067200678076513610761884378788574840767104311293424564958416000⟩, ⟨28, 43, 3793003327264702889530412114487318933225389063171623370685341179953067200678076513610761884378788574840767104311293424564958416000⟩, ⟨29, 46, 31656544537765622439297265742100718230806410245220484686741224024760736164195836756126404446606505254959146183085871188251748975000⟩, ⟨33, 41, 39935948493796631384959627551573213768094240617047380681735082615852005622523978676959464071103591244717692107892945191332975630000⟩, ⟨35, 48, 7007882975289397633356245104663016139283128837187166913780284463524086475943465324640805843748211736980832360890100618501624520000⟩, ⟨36, 36, 7068080349307280627613600208479408336265625729953928639295739095058410071279770618353279540623196375888447290408281385564928588000⟩, ⟨36, 38, 4712053566204853751742400138986272224177083819969285759530492730038940047519847078902186360415464250592298193605520923709952392000⟩, ⟨36, 46, 4771340892256665368968918302660607159163994612014851171165723218436585354463477539960583672390057072126008728864233714325559014000⟩, ⟨36, 48, 18164078923288180645587381513013195400527458787179252518951048020055925272698895784664069559233017218876819752467235123577557062000⟩, ⟨37, 42, 16521848948474004171501045425253055389982684612683004492566043970817598409318365719476497987800506536982349978540777814774229820000⟩, ⟨38, 42, 4712053566204853751742400138986272224177083819969285759530492730038940047519847078902186360415464250592298193605520923709952392000⟩, ⟨39, 41, 53489967376539730521673198114531395410598952584045279579778504594565413591380601743079039755841779788379454277844490225967197662000⟩, ⟨39, 47, 1796870859300614811387553081430488233817837278690388945383383198043279362991190140718571683792547245126976505225343887471594948000⟩, ⟨39, 48, 9028997050771412313121307098616552678003915269941146936740105634888279532048899526964748398684290194457912998306231086736151012000⟩, ⟨41, 44, 45123306989629519159092438717335784872185233215804315363324201390203970818630934850845435274577070923803471562963793534312841132000⟩, ⟨41, 46, 27782467952170953833752994950743095199749885229264853479671919636000827695236951652565854194329903747000902563707146195267859262600⟩, ⟨42, 43, 17789649783600317616936561363882613405787434456684742303681991347061347959124317774281943086218872463556062848061402857957416417000⟩, ⟨42, 45, 1367729520314440064995324236672979439697629316412599645741091742716336526259877206060521711326489623309760695681953776036870296000⟩, ⟨43, 43, 31406418753763523694097879938706342185525964534640964807734873612713243927836758539781701991719737806031073916947908749233463551000⟩, ⟨43, 44, 17690146073548433754226560945067245802459522880736543442724132892058888416495806850979081121866627825437911022607393499568236612400⟩, ⟨45, 45, 2356026783102426875871200069493136112088541909984642879765246365019470023759923539451093180207732125296149096802760461854976196000⟩, ⟨45, 48, 6459313597752487813430484082991623999816175776318705429083123782346203086691281154593754686461545084682177261618765629702378640000⟩, ⟨46, 46, 7117616626716980271029094910401355034474860626102799298922139724276849389175644586780678677188623923453717706326081360713377108250⟩, ⟨46, 47, 13437272081442160677762886446764634279617591548794765735266157209569027774166891648953419675688973054105011697479273323201448270800⟩, ⟨47, 47, 369514114177477728117064169516335785754608632043854767873705390751655568037588414804607140871421128954683272172674937713401198000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 18
  halves := tab [⟨⟨2544, 12⟩, 19664300606988527821116419190387269677489158364089901075999254453027845523171060949687931232715570323080504923140399985172851128000, leaf145_low0, leaf145_high0⟩, ⟨⟨7104, 5⟩, 13192422854029642963531022639161534800062675761337886104722125867405218943869914533374561187124691258934124797087089013916785816000, leaf145_low1, leaf145_high1⟩, ⟨⟨6384, 8⟩, 10629643219572336843037943313352570755752424593701000700806391527714915853585658244603942247140181839417992456183240842437191516000, leaf145_low2, leaf145_high2⟩, ⟨⟨2424, 10⟩, 27738018126424232389837207032274728617177512750091064880127109391341180264533203156715580482482825313706992769028244201450657778000, leaf145_low3, leaf145_high3⟩, ⟨⟨2424, 7⟩, 14425488775762140656564288041783898924046776350238822312823555167752041394185217189246139265046970151492816136222979912817236928000, leaf145_low4, leaf145_high4⟩, ⟨⟨3384, 6⟩, 5995003815466007020836895590882814999829389469071777700491409630555150959501290101622090449472825475534988422662913250431047150000, leaf145_low5, leaf145_high5⟩, ⟨⟨7104, 0⟩, 12628394523714069924433179523065043272613584195120387945305418016364012588744068932984479179240865339545864801685066452394481483000, leaf145_low6, leaf145_high6⟩, ⟨⟨13831, 3⟩, 17700302741788374918760017397407959811741168830508875087270819329859016177474013118287435936436309588895284425250990833901722212000, leaf145_low7, leaf145_high7⟩, ⟨⟨13831, 7⟩, 1896501663632351444765206057243659466612694531585811685342670589976533600339038256805380942189394287420383552155646712282479208000, leaf145_low8, leaf145_high8⟩, ⟨⟨4801, 8⟩, 11280672858494653408492299733086359642148101547136346543186403583341899859794427557146080715393211946656059202822105999724672622400, leaf145_low9, leaf145_high9⟩, ⟨⟨5056, 0⟩, 24029400855927739563689083753961462381906385967879464299795588987967002958435871671019770950638551504783426631373377212789310602000, leaf145_low10, leaf145_high10⟩, ⟨⟨11576, 6⟩, 259583665209678104002237579085225889492612564010807974431278037003038036546405861400236516462173343090664998701304143743664341595, leaf145_low11, leaf145_high11⟩, ⟨⟨11576, 2⟩, 28351691093822998593152189488740983675079670111818743306678594112388551509323760748678314563953684280824404113475771728031424543000, leaf145_low12, leaf145_high12⟩, ⟨⟨9247, 5⟩, 3688577836016740376585969152187934486573535545446649725488853101286508512204701405331957605146335248179964457567376820513880520000, leaf145_low13, leaf145_high13⟩, ⟨⟨4803, 2⟩, 11872633032659299440824507127669308486322099216542471047207902193920295352573828766149232849222772763223995928565164448055259756000, leaf145_low14, leaf145_high14⟩, ⟨⟨9278, 0⟩, 2581170908299624084994000786384167036762701201463401327678244887713824544190250373245289655217090869150115241323702220275984413600, leaf145_low15, leaf145_high15⟩, ⟨⟨4803, 8⟩, 818660704997670761636491708021737365022694025789670353002716542453733623799440298765529092653371909878575554379934224684355348000, leaf145_low16, leaf145_high16⟩, ⟨⟨10552, 6⟩, 918880230830718952220310014460976599973849784109054776747886856647922253261613668673403598096188825099699110447094314136864926000, leaf145_low17, leaf145_high17⟩] }

def tree145 : ProofTree 35 := .leaf leaf145_data

theorem checked145 : CheckTree geSystem144 graph tree145 := by decide +kernel

def leaf146_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf146_high0 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf146_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf146_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf146_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf146_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf146_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf146_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf146_high5 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf146_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 29, 31], coeff := tab [1, 1, 1] }

def leaf146_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf146_low7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf146_high7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf146_low8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf146_high8 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf146_high9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf146_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf146_high10 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf146_low11 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_high11 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_low12 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf146_high12 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf146_low13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf146_high13 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf146_low14 : Dual 35 := { den := 2, massCoeff := 2, terms := 5, row := tab [1, 3, 8, 27, 28], coeff := tab [1, 1, 3, 1, 1] }

def leaf146_high14 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf146_data : Leaf 35 := {
  den := 4080704
  productCount := 73
  products := tab [⟨1, 14, 343722⟩, ⟨1, 16, 222790⟩, ⟨1, 25, 343722⟩, ⟨1, 42, 1205906⟩, ⟨4, 14, 1022222⟩, ⟨4, 36, 143730⟩, ⟨4, 38, 102390⟩, ⟨4, 47, 980206⟩, ⟨5, 14, 19710⟩, ⟨5, 28, 169026⟩, ⟨5, 38, 146164⟩, ⟨10, 33, 632846⟩, ⟨10, 43, 1428030⟩, ⟨10, 46, 119192⟩, ⟨11, 17, 9588⟩, ⟨11, 42, 19710⟩, ⟨11, 48, 479148⟩, ⟨12, 22, 1519174⟩, ⟨12, 36, 292294⟩, ⟨12, 41, 523056⟩, ⟨12, 44, 90342⟩, ⟨12, 47, 687444⟩, ⟨13, 22, 41340⟩, ⟨13, 43, 137720⟩, ⟨14, 14, 411694⟩, ⟨14, 23, 23530⟩, ⟨14, 36, 128354⟩, ⟨14, 38, 146164⟩, ⟨14, 45, 388164⟩, ⟨15, 15, 729894⟩, ⟨15, 25, 82622⟩, ⟨15, 27, 744508⟩, ⟨15, 33, 303050⟩, ⟨15, 36, 18202⟩, ⟨15, 38, 18202⟩, ⟨15, 43, 108644⟩, ⟨15, 46, 83120⟩, ⟨15, 47, 343722⟩, ⟨16, 22, 100272⟩, ⟨16, 28, 120932⟩, ⟨16, 44, 220514⟩, ⟨17, 17, 717942⟩, ⟨17, 19, 31752⟩, ⟨17, 22, 174696⟩, ⟨17, 25, 247788⟩, ⟨17, 36, 675004⟩, ⟨17, 42, 206448⟩, ⟨17, 44, 862890⟩, ⟨17, 46, 1173746⟩, ⟨19, 20, 261730⟩, ⟨19, 38, 454614⟩, ⟨20, 25, 41340⟩, ⟨21, 27, 343722⟩, ⟨22, 22, 559038⟩, ⟨22, 33, 174696⟩, ⟨22, 44, 10476⟩, ⟨22, 45, 174696⟩, ⟨22, 47, 343722⟩, ⟨25, 25, 438400⟩, ⟨25, 42, 436426⟩, ⟨25, 46, 26972⟩, ⟨27, 27, 584946⟩, ⟨27, 38, 41340⟩, ⟨27, 41, 174696⟩, ⟨27, 43, 174696⟩, ⟨27, 45, 174696⟩, ⟨28, 33, 343722⟩, ⟨28, 44, 837936⟩, ⟨28, 45, 343722⟩, ⟨33, 46, 358234⟩, ⟨38, 45, 137720⟩, ⟨41, 46, 242544⟩, ⟨44, 48, 380264⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨6640, 9⟩, 305914, leaf146_low0, leaf146_high0⟩, ⟨⟨11576, 2⟩, 378842, leaf146_low1, leaf146_high1⟩, ⟨⟨6624, 9⟩, 19457, leaf146_low2, leaf146_high2⟩, ⟨⟨3384, 6⟩, 582976, leaf146_low3, leaf146_high3⟩, ⟨⟨9247, 9⟩, 712553, leaf146_low4, leaf146_high4⟩, ⟨⟨13831, 3⟩, 17546, leaf146_low5, leaf146_high5⟩, ⟨⟨13831, 7⟩, 355846, leaf146_low6, leaf146_high6⟩, ⟨⟨2544, 3⟩, 238201, leaf146_low7, leaf146_high7⟩, ⟨⟨9278, 8⟩, 121272, leaf146_low8, leaf146_high8⟩, ⟨⟨12935, 10⟩, 110257, leaf146_low9, leaf146_high9⟩, ⟨⟨9735, 3⟩, 219200, leaf146_low10, leaf146_high10⟩, ⟨⟨4803, 2⟩, 274725, leaf146_low11, leaf146_high11⟩, ⟨⟨6851, 2⟩, 205847, leaf146_low12, leaf146_high12⟩, ⟨⟨4801, 8⟩, 383698, leaf146_low13, leaf146_high13⟩, ⟨⟨4833, 8⟩, 154370, leaf146_low14, leaf146_high14⟩] }

def tree146 : ProofTree 35 := .leaf leaf146_data

theorem checked146 : CheckTree leSystem144 graph tree146 := by decide +kernel

def tree144 : ProofTree 34 := .split normal144 beta144 tree145 tree146

theorem checked144 : CheckTree leSystem130 graph tree144 := ⟨checked145, checked146⟩

def tree130 : ProofTree 33 := .split normal130 beta130 tree131 tree144

theorem checked130 : CheckTree leSystem118 graph tree130 := ⟨checked131, checked144⟩

def tree118 : ProofTree 32 := .split normal118 beta118 tree119 tree130

theorem checked118 : CheckTree leSystem0 graph tree118 := ⟨checked119, checked130⟩

def tree0 : ProofTree 31 := .split normal0 beta0 tree1 tree118

theorem checked0 : CheckTree rootSystem graph tree0 := ⟨checked1, checked118⟩

def tree : ProofTree 31 := tree0

theorem checked : CheckTree rootSystem graph tree := checked0


end E128Session1a4f.Numeric.Shard010
