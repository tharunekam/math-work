import FactorGuard

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SevenHigh.SampleBaseline.ElevenP17C3161
open SevenHigh

def node0 : SharpCert := .node 175544 2808704 []
def node1 : SharpCert := .node 167936 2686976 [(167863,node0)]
def node2 : SharpCert := .node 131576 2105216 [(131071,node1)]
def node3 : SharpCert := .node 131072 2097152 []
def node4 : SharpCert := .node 131072 2097152 [(131071,node3)]
def node5 : SharpCert := .node 31294 500704 [(20983,node2), (31231,node4)]
def node6 : SharpCert := .node 20984 335744 []
def node7 : SharpCert := .node 20992 335872 [(15493,.cut), (16381,node5), (20983,node6)]
def node8 : SharpCert := .node 30616 489856 []
def node9 : SharpCert := .node 25150 402400 [(25111,node8)]
def node10 : SharpCert := .node 25112 401792 []
def node11 : SharpCert := .node 25158 402528 [(16381,node9), (25111,node10)]
def node12 : SharpCert := .node 20990 335840 [(20983,node6)]
def node13 : SharpCert := .node 29688 475008 []
def node14 : SharpCert := .node 25150 402400 [(18541,node12), (20983,node6), (25111,node13)]
def node15 : SharpCert := .node 25216 403456 [(9343,node7), (15493,node11), (16381,node14), (18541,node12), (20983,node6), (25111,node10)]

theorem checked : SevenHighStrong.sharpCheck [([15493, 9343, 8191, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547],15494)] 64 [8191, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547] 8192 node15 = true := by decide +kernel

end SevenHigh.SampleBaseline.ElevenP17C3161
#print axioms SevenHigh.SampleBaseline.ElevenP17C3161.checked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SevenHigh.SampleBaseline.ElevenP17C3027
open SevenHigh

def node0 : SharpCert := .node 16214130560 259426088960 []
def node1 : SharpCert := .node 8588877824 137422045184 []
def node2 : SharpCert := .node 8589934592 137438953472 [(4537188223,node0), (8588877823,node1)]
def node3 : SharpCert := .node 4537188224 72595011584 []
def node4 : SharpCert := .node 4553813504 72861016064 [(2147483647,node2), (4537188223,node3)]
def node5 : SharpCert := .node 3674210304 58787364864 []
def node6 : SharpCert := .node 2152226816 34435629056 [(1433251327,node4), (2147483647,node5)]
def node7 : SharpCert := .node 164027104 2624433664 []
def node8 : SharpCert := .node 120406016 1926496256 []
def node9 : SharpCert := .node 221130368 3538085888 []
def node10 : SharpCert := .node 222093312 3553492992 [(63463423,node6), (89578207,node7), (116916223,node8), (221130367,node9)]
def node11 : SharpCert := .node 89578208 1433251328 []
def node12 : SharpCert := .node 116916224 1870659584 []
def node13 : SharpCert := .node 116940800 1871052800 [(89578207,node11), (116916223,node12)]
def node14 : SharpCert := .node 89586922 1433390752 [(89578207,node11)]
def node15 : SharpCert := .node 117440480 1879047680 [(31981567,.cut), (35446783,node10), (63463423,node13), (67042537,node14), (89578207,node11), (116916223,node12)]

theorem checked : SevenHighStrong.sharpCheck [([31981567, 16777183, 1048447, 524287, 12553, 8191, 6277, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547],31981568)] 64 [16777183, 1048447, 524287, 12553, 8191, 6277, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547] 16777184 node15 = true := by decide +kernel

end SevenHigh.SampleBaseline.ElevenP17C3027
#print axioms SevenHigh.SampleBaseline.ElevenP17C3027.checked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SevenHigh.SampleBaseline.ElevenP17C3070
open SevenHigh

def node0 : SharpCert := .node 136501984 2184031744 []
def node1 : SharpCert := .node 116916224 1870659584 []
def node2 : SharpCert := .node 233803904 3740862464 []
def node3 : SharpCert := .node 234356736 3749707776 [(89578207,node0), (116916223,node1), (233803903,node2)]
def node4 : SharpCert := .node 89578208 1433251328 []
def node5 : SharpCert := .node 89936672 1438986752 [(31981567,node3), (89578207,node4)]
def node6 : SharpCert := .node 89710592 1435369472 [(89578207,node4)]
def node7 : SharpCert := .node 35454976 567279616 [(35446783,node6)]
def node8 : SharpCert := .node 89677824 1434845184 [(89578207,node4)]
def node9 : SharpCert := .node 89710592 1435369472 [(63463423,node8), (89578207,node4)]
def node10 : SharpCert := .node 63463424 1015414784 []
def node11 : SharpCert := .node 67042538 1072680608 []
def node12 : SharpCert := .node 67108862 1073741792 [(17584927,node5), (31981567,node7), (35446783,node9), (63463423,node10), (67042537,node11)]

theorem checked : SevenHighStrong.sharpCheck [] 64 [1048573, 524287, 12553, 8191, 6277, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547] 1048574 node12 = true := by decide +kernel

end SevenHigh.SampleBaseline.ElevenP17C3070
#print axioms SevenHigh.SampleBaseline.ElevenP17C3070.checked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace SevenHigh.SampleBaseline.ElevenP17C3114
open SevenHigh

def node0 : SharpCert := .node 3183476736 50935627776 []
def node1 : SharpCert := .node 2650800128 42412802048 [(2147483647,node0)]
def node2 : SharpCert := .node 7842870734 125485931744 []
def node3 : SharpCert := .node 7847303912 125556862592 [(7842870733,node2)]
def node4 : SharpCert := .node 3925868544 62813896704 [(3921435367,node3)]
def node5 : SharpCert := .node 2151123806 34417980896 [(2046820351,node1), (2147483647,node4)]
def node6 : SharpCert := .node 505413374 8086613984 [(490179421,node5)]
def node7 : SharpCert := .node 2901120 46417920 [(2096893,node6)]
def node8 : SharpCert := .node 6125864 98013824 []
def node9 : SharpCert := .node 6127358 98037728 [(6125863,node8)]
def node10 : SharpCert := .node 2098482 33575712 [(1606783,node7), (2096893,node9)]
def node11 : SharpCert := .node 4783870 76541920 []
def node12 : SharpCert := .node 2097778 33564448 [(2096893,node11)]
def node13 : SharpCert := .node 2096894 33550304 []
def node14 : SharpCert := .node 2098304 33572864 [(1929841,node12), (2096893,node13)]
def node15 : SharpCert := .node 3188462 51015392 []
def node16 : SharpCert := .node 3194622 51113952 [(3188461,node15)]
def node17 : SharpCert := .node 3191410 51062560 [(2096893,node16), (3188461,node15)]
def node18 : SharpCert := .node 2146176 34338816 [(1099057,node10), (1606783,node14), (1929841,node17), (2096893,node16)]

theorem checked : SevenHighStrong.sharpCheck [] 64 [1048447, 12553, 8191, 6277, 4327, 541, 271, 223, 127, 73, 61, 43, 37, 31, 19, 17, 11, 7, 5, 23, 137, 547] 1048448 node18 = true := by decide +kernel

end SevenHigh.SampleBaseline.ElevenP17C3114
#print axioms SevenHigh.SampleBaseline.ElevenP17C3114.checked

