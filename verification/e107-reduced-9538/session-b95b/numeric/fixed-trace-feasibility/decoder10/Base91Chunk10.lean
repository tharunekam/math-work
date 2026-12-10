import Init
set_option maxRecDepth 131072
set_option maxHeartbeats 0

/- Standalone numerical diagnostic. The two structures mirror Fleet107.
DecidableEq for Step is only needed to test this single equality. -/
namespace Fleet107
structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr
structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause
  deriving DecidableEq
end Fleet107

namespace E107Base91
open Fleet107

private structure Reader where
  bytes : List UInt8
  bits : Nat
  buf : Nat

private def digit (b : UInt8) : Nat :=
  let c := b.toNat
  c - (if c > 92 then 36 else 35)

private def refill (s : Reader) : Reader :=
  match s.bytes with
  | a :: b :: tail =>
    ⟨tail, s.bits + 13, s.buf ||| ((digit a + 91 * digit b) <<< s.bits)⟩
  | _ => ⟨[], s.bits + 13, s.buf⟩

private def takeBits (s : Reader) (width : Nat) : Nat × Reader :=
  let s := if s.bits < width then refill s else s
  let s := if s.bits < width then refill s else s
  (s.buf &&& (((1 : Nat) <<< width) - 1), ⟨s.bytes, s.bits - width, s.buf >>> width⟩)

private def parents : Nat → Reader → List Nat × Reader
  | 0, s => ([], s)
  | n + 1, s =>
    let (x, s) := takeBits s 14
    let (xs, s) := parents n s
    (x :: xs, s)

private def steps : Nat → Reader → List Step
  | 0, _ => []
  | n + 1, s =>
    let (k, s) := takeBits s 9
    let (x, s) := takeBits s 14
    let (xs, s) := parents (k - 1) s
    ⟨x, xs, ⟨0,0⟩⟩ :: steps n s

def decode (packet : List String) : List Step :=
  let (n, s) := takeBits ⟨packet.flatMap (fun s => s.toByteArray.data.toList), 0, 0⟩ 11
  steps n s

end E107Base91

open Fleet107
private def packet10 : List String := [",PPxh?gL~v$06W4P.^5=@hrQ'{X`[721","$@=V)/or@g--BCw]LT?K(S],nnfFd/&e","wJ/l8=NWw1l@T_l?)]d9'V)^&fk$@tnd",">>6nG0m;IXq,%7E>d`*jV{>QX*6I]Q2F","_h90;*T_'@Z%EE?hW7F*;ss/yTg_%_J%","F?8dI:7j{qC+_&x`L7x&>^^mh)&tT=[j","4Vslf=1e%;7zeur4C)Sqf6*u.i8=NWw1","l@T_l?9]-;IPJ}%zR1h#_Jq(;fsJ03xl","m-'#x)406f(eVadApGsx[`Lb03#*vZS%","z|wi7.KIbK<2<,Q9yR&HC$^t13f5LfIU","m?$FPcWgL}=WH'6dj2oX8cJ)/0D;GM]<","X=)Wj=U8%LIp?K.^8kJWp1`@<_C?D[#9","_Az90=63Lpv/{]wuG:xQ{o.bcE,,k[&N","voK$,X?oKxh?gL$@.0:k]<sFw]N6H%w<","V@/+v?*46z)n[F9kLWt1`@<_C?D[#9)0",":.?U*uDq>dL-osQ]Nw%^:kdK2)N,&bO@","o^<>BUjpS+1uMIMYaxKsc?G]_*;2,A-`","0D5fcwUPfo4WJ-;W'v}^$#nQOWc8u@OY","+g}x;?C:.OgeuzjjC&}X*&BCG^O6xH'S",";`N_$(U/T{)n[F9kLWt1b@4_3?$[ZD7t","_BLb~D-]N7TTd9s*R&.'V*h1.j992In0","m+xFB[^g~1JiG]#>1c2V(/t{$O)GXZNv","?DsCRY^;w$MVgQQWs)3#&wv@d_QO?,Q9","yRHBo=lr^-O6KVicvevys|&Mr-u`XmS_","R^3,}X*&BCw]]TrM*aoeAD>;(qE^U'-,","VjQLY-/4o]=01,v>;Z,6XCT_@y-^7kIW","n1Y@,_+?$[vC*>`cZF0f?H,g`t>nv4a^","1'{4]BzD9MFZn0E@1x+4)B+ZFby__*WT","#5Xl^;9SLu(zreF5Zxa@Pzxv)p,4@2ZV","q0#`h#)b[@k^%|9H##d./^Hc{>5#3yww","dL~__z;dQ{/fuzi<Zt@g'31GMK`;brO5","eFpl]11N3*w=-,8cUQ%w48o]=0w^]>VY","=3j@`M)nZF6=IWl1U@(_'#"]

private def fixedTrace : List Step := [
  ⟨3644,[6858,6151,9479,2620,8225,5289,5288,1554,1557,5103,5292,1181,5130,1898,1193,8233,8123,1841,2943,2635,9317,5578,6417,6171,6634,8473,9156,8971,3363,9551,9550,9549,9547,9546,9543,9540,9536],⟨0,0⟩⟩,
  ⟨3369,[2799,6666,2788,6748,6227,6266,3346,6122,3586,3644,2491,6858,1594,6116,9479,5397,2486,8225,3308,2908,5289,5288,5287,237,1564,1554,234,6698,5089,8210,3875,8053,3546,4280,6997,4263,6390,3547,8382,8233,2906,9530,7301,2921,3290,1841,2943,9321,9317,6631,5312,5578,6417,6634,6632,8473,9156,8315,3363,1175,9551,9550,9549,9547,9546,9543,9541,9540,9536,9535,9534],⟨0,0⟩⟩,
  ⟨6146,[2616,9092,1431,7127,3937,3935,8,630,4696,1506,2788,5470,6231,5556,9020,1653,7131,5097,3964,461,8094,7277,4351,6581,7399,3115,13,656,9553,1974,9552,5883,3408,6047,6390,4751,2446,2921,3264,2943,9317,6753,6587,6417,6634,1171,9387,9300,9156,3363,1175,1172,5286,9551,9550,9549,9547,9546,9543,9542,9541,9540,9538,9536,9534],⟨0,0⟩⟩,
  ⟨6666,[3369,6748,5849,3346,1961,2621,2788,6148,6231,6315,9020,2583,7123,3935,8,1431,619,3644,6858,9479,9554,9552,4665,3264,2635,6587,6171,1171,9300,8971,1172,5286,9551,9550,9549,9547,9546,9541,9540,9538,9536,9534],⟨0,0⟩⟩,
  ⟨4352,[2620,461,7132,7131,6151,3644,6858,9479,9554,7409,561,4527,7555,9551,9550,9549,9543],⟨0,0⟩⟩,
  ⟨9313,[6605,7277,3277,3964,1660,1653,5573,5556,5478,5470,1508,1506,1976,5891,3543,6858,9479,9554,3966,13,656,9553,1974,9552,3287,5883,6627,3408,6049,6047,7287,4751,2446,3264,561,2943,6753,6587,4527,6417,9387,9300,7555,9156,9551,9550,9549,9547,9546,9542,9538,9536,9534],⟨0,0⟩⟩,
  ⟨3650,[6864,5830,6849,1954,3613,1187,6536,5121,3000,2752,2684,6381,5108,2916,1181,2610,1894,1488,5424,5573,1660,3277,6605,9313,9289,8094,5097,2458,9020,6122,6063,6231,6227,2788,4696,630,9557,625,8,3937,9556,9555,3966,13,656,9553,6293,8210,3875,3546,4681,6997,3547,8145,9209,7287,4751,2603,9530,3290,6685,3264,561,2943,2635,9321,6631,3419,6587,4527,6417,6171,6634,6632,9300,7555,9156,8971,3363,1175,5684,9551,9550,9549,9547,9546,9543,9542,9541,9540,9538,9536,9535,9534],⟨0,0⟩⟩,
  ⟨5328,[1448,3477,1912,6762,5727,6777,3002,3507,3029,6536,5756,3089,1922,3308,1181,5287,5103,1432,9558,1459,5355,5573,1660,3277,6605,9313,9289,8094,5097,2491,2458,9020,6122,6063,6231,6227,2788,4696,630,9557,8,3937,9556,9555,3966,13,656,9553,6698,5089,8210,3875,8053,3546,6997,6390,3547,8382,7287,4751,9530,8123,2921,3290,1841,561,2943,9321,9317,6631,5578,4527,6417,6634,6632,8473,7555,9156,3363,1175,9551,9550,9549,9547,9546,9543,9542,9541,9540,9538,9536,9535],⟨0,0⟩⟩
]

theorem decodedCase10 : E107Base91.decode packet10 = fixedTrace := by
  decide +kernel

#print axioms decodedCase10
