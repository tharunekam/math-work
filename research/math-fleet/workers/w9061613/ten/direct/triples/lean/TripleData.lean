import TripleNodes00
import TripleNodes01
import TripleNodes02
import TripleNodes03
import TripleNodes04
import TripleNodes05
import TripleNodes06
import TripleNodes07
import TripleNodes08
import TripleNodes09
import TripleNodes10
import TripleNodes11
import TripleNodes12
import TripleNodes13
import TripleNodes14
import TripleNodes15
import TripleNodes16
import TripleNodes17
import TripleNodes18
import TripleNodes19
import TripleNodes20
import TripleNodes21
import TripleNodes22
import TripleNodes23
import TripleNodes24
import TripleNodes25
import TripleNodes26
import TripleRoots0
import TripleRoots1
import TripleRoots2
import TripleRoots3
import TripleRoots4
import TripleRoots5
import TripleRoots6
import TripleRoots7
import TripleRoots8
import NinePairAll
namespace PentominoTripleTable
open PentominoCornerSearch (Node)
open PentominoDirectDouble (ways)

def node (i : Nat) : Node :=
  match i/8192 with
  | 0 => TripleNodes00Lookup (i%8192)
  | 1 => TripleNodes01Lookup (i%8192)
  | 2 => TripleNodes02Lookup (i%8192)
  | 3 => TripleNodes03Lookup (i%8192)
  | 4 => TripleNodes04Lookup (i%8192)
  | 5 => TripleNodes05Lookup (i%8192)
  | 6 => TripleNodes06Lookup (i%8192)
  | 7 => TripleNodes07Lookup (i%8192)
  | 8 => TripleNodes08Lookup (i%8192)
  | 9 => TripleNodes09Lookup (i%8192)
  | 10 => TripleNodes10Lookup (i%8192)
  | 11 => TripleNodes11Lookup (i%8192)
  | 12 => TripleNodes12Lookup (i%8192)
  | 13 => TripleNodes13Lookup (i%8192)
  | 14 => TripleNodes14Lookup (i%8192)
  | 15 => TripleNodes15Lookup (i%8192)
  | 16 => TripleNodes16Lookup (i%8192)
  | 17 => TripleNodes17Lookup (i%8192)
  | 18 => TripleNodes18Lookup (i%8192)
  | 19 => TripleNodes19Lookup (i%8192)
  | 20 => TripleNodes20Lookup (i%8192)
  | 21 => TripleNodes21Lookup (i%8192)
  | 22 => TripleNodes22Lookup (i%8192)
  | 23 => TripleNodes23Lookup (i%8192)
  | 24 => TripleNodes24Lookup (i%8192)
  | 25 => TripleNodes25Lookup (i%8192)
  | 26 => TripleNodes26Lookup (i%8192)
  | _ => (289,[])

def byFirst (a : Nat) : Array (Array Nat) :=
  match a with
  | 0 => roots0
  | 1 => roots1
  | 2 => roots2
  | 3 => roots3
  | 4 => roots4
  | 5 => roots5
  | 6 => roots6
  | 7 => roots7
  | 8 => roots8
  | 9 => roots9
  | 10 => roots10
  | 11 => roots11
  | 12 => roots12
  | 13 => roots13
  | 14 => roots14
  | 15 => roots15
  | 16 => roots16
  | 17 => roots17
  | 18 => roots18
  | 19 => roots19
  | 20 => roots20
  | 21 => roots21
  | 22 => roots22
  | 23 => roots23
  | 24 => roots24
  | 25 => roots25
  | 26 => roots26
  | 27 => roots27
  | 28 => roots28
  | 29 => roots29
  | 30 => roots30
  | 31 => roots31
  | 32 => roots32
  | 33 => roots33
  | 34 => roots34
  | 35 => roots35
  | 36 => roots36
  | 37 => roots37
  | 38 => roots38
  | 39 => roots39
  | 40 => roots40
  | 41 => roots41
  | 42 => roots42
  | 43 => roots43
  | 44 => roots44
  | 45 => roots45
  | 46 => roots46
  | 47 => roots47
  | 48 => roots48
  | 49 => roots49
  | 50 => roots50
  | 51 => roots51
  | 52 => roots52
  | 53 => roots53
  | 54 => roots54
  | 55 => roots55
  | 56 => roots56
  | 57 => roots57
  | 58 => roots58
  | 59 => roots59
  | 60 => roots60
  | 61 => roots61
  | 62 => roots62
  | 63 => roots63
  | 64 => roots64
  | 65 => roots65
  | 66 => roots66
  | 67 => roots67
  | 68 => roots68
  | 69 => roots69
  | 70 => roots70
  | 71 => roots71
  | 72 => roots72
  | 73 => roots73
  | 74 => roots74
  | 75 => roots75
  | 76 => roots76
  | 77 => roots77
  | 78 => roots78
  | 79 => roots79
  | 80 => roots80
  | _ => #[]

def flags (a : Nat) : Array Nat :=
  match a with
  | 0 => flags0
  | 1 => flags1
  | 2 => flags2
  | 3 => flags3
  | 4 => flags4
  | 5 => flags5
  | 6 => flags6
  | 7 => flags7
  | 8 => flags8
  | 9 => flags9
  | 10 => flags10
  | 11 => flags11
  | 12 => flags12
  | 13 => flags13
  | 14 => flags14
  | 15 => flags15
  | 16 => flags16
  | 17 => flags17
  | 18 => flags18
  | 19 => flags19
  | 20 => flags20
  | 21 => flags21
  | 22 => flags22
  | 23 => flags23
  | 24 => flags24
  | 25 => flags25
  | 26 => flags26
  | 27 => flags27
  | 28 => flags28
  | 29 => flags29
  | 30 => flags30
  | 31 => flags31
  | 32 => flags32
  | 33 => flags33
  | 34 => flags34
  | 35 => flags35
  | 36 => flags36
  | 37 => flags37
  | 38 => flags38
  | 39 => flags39
  | 40 => flags40
  | 41 => flags41
  | 42 => flags42
  | 43 => flags43
  | 44 => flags44
  | 45 => flags45
  | 46 => flags46
  | 47 => flags47
  | 48 => flags48
  | 49 => flags49
  | 50 => flags50
  | 51 => flags51
  | 52 => flags52
  | 53 => flags53
  | 54 => flags54
  | 55 => flags55
  | 56 => flags56
  | 57 => flags57
  | 58 => flags58
  | 59 => flags59
  | 60 => flags60
  | 61 => flags61
  | 62 => flags62
  | 63 => flags63
  | 64 => flags64
  | 65 => flags65
  | 66 => flags66
  | 67 => flags67
  | 68 => flags68
  | 69 => flags69
  | 70 => flags70
  | 71 => flags71
  | 72 => flags72
  | 73 => flags73
  | 74 => flags74
  | 75 => flags75
  | 76 => flags76
  | 77 => flags77
  | 78 => flags78
  | 79 => flags79
  | 80 => flags80
  | _ => #[]

def outer : Array Nat := #[9,10,11,12,13,14,24,25,26,27,28,29,39,40,41,42,43,44,54,55,56,57,58,59,69,70,71,72,73,74,84,85,86,87,88,89,99,100,101,102,103,104,114,115,116,117,118,119,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]

def extra (k : Nat) :=
  if k<81 then PentominoDirectDouble.point k else
    let z := (outer[k-81]?).getD 0
    17*(z/15)+z%15

def marked (a b k : Nat) := PentominoDirectDouble.marked a b ||| 2^(extra k)

def third (b : Nat) (annulus : Bool) :=
  (List.range (80-b)).map (fun x=>b+1+x) ++
  (if annulus then (List.range 144).map (fun z=>81+z) else [])

def rank (b k : Nat) := if k<81 then k-(b+1) else (80-b)+(k-81)

def root (a b k : Nat) :=
  let row := ((byFirst a)[b]?).getD #[]
  (row[rank b k]?).getD 0-1

def accepted (a b k : Nat) := (((flags a)[b]?).getD 0).testBit k

def valid (a b k : Nat) :=
  accepted a b k || PentominoCornerSearch.check PentominoDirectDouble.core ways node 53
    (root a b k) (marked a b k)

def pair (a b : Nat) :=
  decide (b≤a) || (third b (PentominoNinePairTable.accepted a b)).all (valid a b)

end PentominoTripleTable
