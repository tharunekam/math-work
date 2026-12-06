module
prelude
public import MinimalBatchCatalogue

@[expose] public section
namespace Erdos41.MinimalBatchWitnesses
open MinimalBatchCatalogue

structure Triple where
  a : Nat
  b : Nat
  c : Nat

def pairs (a : Nat) : List Nat → List Triple
  | [] => []
  | b::bs => ((b::bs).map fun c => ⟨a,b,c⟩) ++ pairs a bs

def triples : List Nat → List Triple
  | [] => []
  | a::as => pairs a (a::as) ++ triples as

def Triple.value (t : Triple) := t.a+t.b+t.c
def Triple.multiplicity (t : Triple) (x : Nat) : Nat := [t.a,t.b,t.c].count x

def insertTriple (x : Triple) : List Triple → List Triple
  | [] => [x]
  | y::ys => if x.value≤y.value then x::y::ys else y::insertTriple x ys

def sortedTriples : List Triple → List Triple
  | [] => []
  | x::xs => insertTriple x (sortedTriples xs)

/-- Adjacent repeats in the sorted list of all unordered triples. A class
of three or more equal sums produces at least two adjacent repeats. -/
def adjacent : List Triple → List (Triple × Triple)
  | a::b::rest =>
    let more := adjacent (b::rest)
    if a.value=b.value then (a,b)::more else more
  | _ => []

structure Example where
  vector : List Int
  old : List Nat
  fresh : List Nat

def valid (w : Example) : Bool :=
  let row := w.old++w.fresh
  let sorted := sortedTriples (triples row)
  decide (row.Pairwise (· < ·)) && !(w.old.isEmpty) && match adjacent sorted with
    | [(a,b)] =>
      let code := w.fresh.map fun n => (a.multiplicity n:Int)-(b.multiplicity n:Int)
      (code==w.vector) || ((code.map Int.neg)==w.vector)
    | _ => false

def audit (r : Nat) (examples : List Example) : Bool :=
  (examples.map Example.vector == catalogue r) && examples.all valid

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def examples2 : List Example := [
  ⟨[-3,1],[131,684],[107627,322066]⟩,
  ⟨[-3,2],[878],[202372,303119]⟩,
  ⟨[-2,1],[231,346,106171],[106932,319458]⟩,
  ⟨[-2,2],[1386,218208],[219730,328141]⟩,
  ⟨[-1,1],[12,283,104716,104821],[105453,314695]⟩,
  ⟨[-1,2],[2,198992,199286],[201040,299658]⟩,
  ⟨[1,1],[183,104650,104755,104980],[106007,208195]⟩]

theorem all_2 : audit 2 examples2=true := by decide +kernel

def examples3 : List Example := [
  ⟨[-3,1,1],[380],[109012,109291,217365]⟩,
  ⟨[-2,-1,1],[358,383],[101741,101922,304663]⟩,
  ⟨[-2,-1,2],[826],[216220,217012,324313]⟩,
  ⟨[-2,1,1],[140,102762],[103323,103581,205687]⟩,
  ⟨[-1,-2,1],[117,122],[105519,105911,317102]⟩,
  ⟨[-1,-2,2],[48],[206168,206942,310002]⟩,
  ⟨[-1,-1,1],[579,618,108791],[109716,109896,327206]⟩,
  ⟨[-1,-1,2],[1328,208188],[209878,210314,313526]⟩,
  ⟨[-1,1,1],[530,104613,105250],[105730,106057,209006]⟩,
  ⟨[1,-3,1],[531],[101250,101400,202419]⟩,
  ⟨[1,-3,2],[796],[203120,2232442,3247103]⟩,
  ⟨[1,-2,1],[417,100880],[101609,101904,202662]⟩,
  ⟨[1,-1,1],[247,108540,108647],[109500,109524,216964]⟩,
  ⟨[2,-3,1],[208],[106076,1163759,3279125]⟩,
  ⟨[2,-2,1],[100269],[100986,1110954,2120205]⟩]

theorem all_3 : audit 3 examples3=true := by decide +kernel

def examples4 : List Example := [
  ⟨[-2,-1,1,1],[526],[101568,101765,102109,202266]⟩,
  ⟨[-2,1,-1,1],[4],[102748,102863,102973,205602]⟩,
  ⟨[-1,-2,1,1],[386],[105320,105433,105789,210011]⟩,
  ⟨[-1,-1,-1,1],[164,415],[103195,103301,103550,309467]⟩,
  ⟨[-1,-1,-1,2],[834],[213868,214028,214202,320632]⟩,
  ⟨[-1,-1,1,1],[187,100512],[101309,101666,102010,201290]⟩,
  ⟨[-1,1,-2,1],[196],[109148,109471,109661,218803]⟩,
  ⟨[-1,1,-1,1],[466,103026],[103927,104203,104502,206786]⟩,
  ⟨[-1,2,-2,1],[363],[100586,100644,1104299,2107896]⟩,
  ⟨[1,-3,1,1],[517],[104438,1148336,1148583,2191987]⟩,
  ⟨[1,-2,-1,1],[123],[104402,104808,105165,210256]⟩,
  ⟨[1,-2,-1,2],[634],[203708,2237688,2237950,3254809]⟩,
  ⟨[1,-1,-2,1],[623],[100602,100716,100813,201117]⟩,
  ⟨[1,-1,-2,2],[354],[217036,2385936,2385966,3470416]⟩,
  ⟨[1,-1,-1,1],[695,109404],[109917,110010,110410,219212]⟩,
  ⟨[1,1,-3,1],[644],[104428,1145527,1145741,2187268]⟩,
  ⟨[1,1,-2,1],[102195],[103128,103393,1130985,2157644]⟩,
  ⟨[2,-2,-1,1],[536],[105108,1152259,1152645,3246947]⟩,
  ⟨[2,-1,-2,1],[574],[107056,1177321,1177569,3318347]⟩,
  ⟨[2,-1,-1,1],[103367],[104412,1145167,1145181,2184891]⟩]

theorem all_4 : audit 4 examples4=true := by decide +kernel

def examples5 : List Example := [
  ⟨[-1,-1,-1,1,1],[506],[101880,102265,102301,102424,203516]⟩,
  ⟨[-1,-1,1,-1,1],[487],[108394,108724,108909,109049,216771]⟩,
  ⟨[-1,1,-1,-1,1],[228],[100852,101163,101565,101854,202880]⟩,
  ⟨[-1,1,1,-2,1],[5],[108390,108654,108765,1192241,2275453]⟩,
  ⟨[-1,2,-1,-1,1],[410],[109632,109837,1204785,1204808,2299551]⟩,
  ⟨[1,-2,-1,1,1],[583],[107714,1183230,1183379,1183627,2258498]⟩,
  ⟨[1,-2,1,-1,1],[648],[107404,1178639,1179037,1179338,2250175]⟩,
  ⟨[1,-1,-2,1,1],[221],[106862,1172548,1172639,1172693,2238271]⟩,
  ⟨[1,-1,-1,-1,1],[98],[104696,104721,104797,104832,209556]⟩,
  ⟨[1,-1,-1,-1,2],[6],[209940,2307316,2308022,2308830,3357114]⟩,
  ⟨[1,-1,1,-2,1],[136],[104500,1147979,1148309,1148670,2192510]⟩,
  ⟨[1,1,-2,-1,1],[657],[109350,1202736,1202951,1203129,2296945]⟩,
  ⟨[1,1,-1,-2,1],[422],[108304,1188937,1189201,1189232,2270424]⟩,
  ⟨[1,1,-1,-1,1],[108073],[108994,109280,1199171,1199459,2288429]⟩,
  ⟨[2,-1,-1,-1,1],[348],[110076,1207079,1207437,1207714,3402078]⟩]

theorem all_5 : audit 5 examples5=true := by decide +kernel

def examples6 : List Example := [
  ⟨[-1,1,1,-1,-1,1],[37],[100926,101258,101485,1108013,1108234,2114430]⟩,
  ⟨[1,-1,-1,-1,1,1],[289],[108430,1192196,1192367,1192597,1192730,2276000]⟩,
  ⟨[1,-1,-1,1,-1,1],[29],[107902,1185852,1186095,1186221,1186314,2264138]⟩,
  ⟨[1,-1,1,-1,-1,1],[145],[104862,1152740,1152815,1152917,1153178,2201158]⟩,
  ⟨[1,1,-1,-1,-1,1],[333],[106206,1168044,1168271,1168573,1168698,2231292]⟩]

theorem all_6 : audit 6 examples6=true := by decide +kernel

end Erdos41.MinimalBatchWitnesses
#print axioms Erdos41.MinimalBatchWitnesses.all_2
#print axioms Erdos41.MinimalBatchWitnesses.all_3
#print axioms Erdos41.MinimalBatchWitnesses.all_4
#print axioms Erdos41.MinimalBatchWitnesses.all_5
#print axioms Erdos41.MinimalBatchWitnesses.all_6
