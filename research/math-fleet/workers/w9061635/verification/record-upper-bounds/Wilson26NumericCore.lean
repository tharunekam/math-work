prelude
import Init.Data.Nat.Sqrt
import Init.Data.Nat.Bitwise
import Init.Data.List.TakeDrop
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Mod
import Init.Data.Bool
import Init.Data.List.Nat.Range

/- Original finite-search refinement of the A059958 computation. The sorted
support-pruning argument comes from @anywheredoor's registered reduction. -/
namespace Wilson26Core

def witness : Nat := 63802619805897502530

def cap : Nat := witness*(witness+1)

def allowed : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759]

def nonsquare (value : Nat) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => nonsquare (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

end Wilson26Core

namespace Wilson26Residues

def hit (mask modulus x : Nat) := mask.testBit (x % modulus)

theorem hit_square (mask modulus x : Nat) (hm : 0 < modulus)
    (h : ∀ n : Fin modulus, hit mask modulus (n.val*n.val) = true)
    (isSq : x.sqrt ^ 2 = x) : hit mask modulus x = true := by
  let y := x.sqrt
  have e : y*y = x := by simpa [y,Nat.pow_succ] using isSq
  have small := h ⟨y % modulus, Nat.mod_lt _ hm⟩
  change mask.testBit (((y % modulus)*(y % modulus)) % modulus) = true at small
  change mask.testBit (x % modulus) = true
  rw [← e, Nat.mul_mod]
  exact small

end Wilson26Residues

namespace Wilson26ModularSearch

def checks : List (Nat × Nat) := [(157, 126304807362733370595828809000324029340048915995),
  (163, 4897055654650805677578640992142773019711325193811),
  (167, 6058870142380879454330449817022811454536025988063),
  (173, 6959499201072490563778903106400207980707536372360787),
  (179, 213639904063009026037015904849907732195616726489756219),
  (181, 2211898081514375631961044640985059119846564062529976891),
  (191, 26252236807386378396776436556232156846523662924177192831),
  (193, 12141444129520299540464513365627305638510449038044929807327),
  (197, 118293807873742757827437296739134280345237452048103702628051),
  (199, 113609121299519182719251449131805282219309388139817713625015),
  (211, 1276851644109113882183330310376468972669945505335701621656087155),
  (223, 2341578194317687999480691957418079046404556494213344638229394998167),
  (227, 64921184177694085253139702133910157218476815637784532535037175340699),
  (229, 622496887405363581323637999554697472253602734436003095745513373030971),
  (233, 11407298157331152343070632129032946256988158338589093115578919345316759),
  (239, 7065734077645836540429506696338911894775431419613439055992324412120959),
  (241, 3503677951953348316105854456354073289344456812647089274464254465766954879),
  (251, 980841963289099760117707917989875854385982037078632413407484287068694360763),
  (257, 189673887108532091883640599555809057228439300247316657175789612993071949523735),
  (263, 594840964307296816185063038393585183677063853173192926460230716038812197665631),
  (269, 580539669191279374314387280562189650426427849693336474503682780225423163520019059),
  (271, 535085064958530634767033622085250785900246216994172156630855133189881184858361783),
  (277, 169649982235686309130470802228531269774199279225300883921181709875809568356557207195)]

def maskOK (z : Nat × Nat) : Bool :=
  decide (0 < z.1) && (List.range z.1).all fun r => Wilson26Residues.hit z.2 z.1 (r*r)

set_option maxRecDepth 10000 in
theorem valid : checks.all maskOK = true := by decide +kernel

def screen (product : Nat) : Bool :=
  !(checks.all fun z => Wilson26Residues.hit z.2 z.1 (4*product+1))

theorem screen_sound (v : Nat) (h : screen v = true) : Wilson26Core.nonsquare v = true := by
  change decide ((4*v+1).sqrt^2 ≠ 4*v+1) = true
  apply decide_eq_true
  intro eq
  have positive : (checks.all fun z => Wilson26Residues.hit z.2 z.1 (4*v+1)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid z hz)
    apply Wilson26Residues.hit_square _ _ _ (of_decide_eq_true ok.1) _ eq
    intro r
    exact List.all_eq_true.mp ok.2 r.val (List.mem_range.mpr r.isLt)
  change (!(checks.all fun z => Wilson26Residues.hit z.2 z.1 (4*v+1))) = true at h
  rw [positive] at h
  contradiction

def check (product : Nat) : Bool :=
  screen product || Wilson26Core.nonsquare product

theorem check_sound (v : Nat) (h : check v = true) : Wilson26Core.nonsquare v = true :=
  (Bool.or_eq_true_iff.mp h).elim (screen_sound v) id

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => check (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

theorem sound (bound : Nat) (ps : List Nat) (k acc : Nat)
    (h : reject bound ps k acc = true) : Wilson26Core.reject bound ps k acc = true := by
  induction ps generalizing k acc with
  | nil =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k =>
      simp only [reject, Wilson26Core.reject] at h ⊢
      by_cases cut : bound < acc * ((p::ps).take (k+1)).prod
      · simp only [if_pos cut]
      · simp only [if_neg cut] at h ⊢
        have both := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih _ _ both.1, ih _ _ both.2⟩

end Wilson26ModularSearch

namespace Wilson26ModularSearch

abbrev holds (i k a : Nat) :=
  reject Wilson26Core.cap (Wilson26Core.allowed.drop i) k a = true

theorem branches (i k a p : Nat)
    (hp : Wilson26Core.allowed.drop i = p :: Wilson26Core.allowed.drop (i+1))
    (includePrime : holds (i+1) k (a*p))
    (excludePrime : holds (i+1) (k+1) a) : holds i (k+1) a := by
  change reject _ (Wilson26Core.allowed.drop i) _ _ = true
  rw [hp, reject]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨includePrime,excludePrime⟩

end Wilson26ModularSearch
#print axioms Wilson26ModularSearch.check_sound
#print axioms Wilson26ModularSearch.sound
#print axioms Wilson26ModularSearch.branches
