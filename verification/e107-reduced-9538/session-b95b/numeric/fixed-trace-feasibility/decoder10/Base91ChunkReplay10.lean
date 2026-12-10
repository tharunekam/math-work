import NumericRows
set_option maxRecDepth 131072
set_option maxHeartbeats 0
open Fleet107 E107Optimized.LazyResolution
private def units : List Nat := [3,212,395,551,682,793,882,955,1011,1053,1082,1103,1115,1121]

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

private def packet10 : List String := [",PPxh?gL~v$06W4P.^5=@hrQ'{X`[721","$@=V)/or@g--BCw]LT?K(S],nnfFd/&e","wJ/l8=NWw1l@T_l?)]d9'V)^&fk$@tnd",">>6nG0m;IXq,%7E>d`*jV{>QX*6I]Q2F","_h90;*T_'@Z%EE?hW7F*;ss/yTg_%_J%","F?8dI:7j{qC+_&x`L7x&>^^mh)&tT=[j","4Vslf=1e%;7zeur4C)Sqf6*u.i8=NWw1","l@T_l?9]-;IPJ}%zR1h#_Jq(;fsJ03xl","m-'#x)406f(eVadApGsx[`Lb03#*vZS%","z|wi7.KIbK<2<,Q9yR&HC$^t13f5LfIU","m?$FPcWgL}=WH'6dj2oX8cJ)/0D;GM]<","X=)Wj=U8%LIp?K.^8kJWp1`@<_C?D[#9","_Az90=63Lpv/{]wuG:xQ{o.bcE,,k[&N","voK$,X?oKxh?gL$@.0:k]<sFw]N6H%w<","V@/+v?*46z)n[F9kLWt1`@<_C?D[#9)0",":.?U*uDq>dL-osQ]Nw%^:kdK2)N,&bO@","o^<>BUjpS+1uMIMYaxKsc?G]_*;2,A-`","0D5fcwUPfo4WJ-;W'v}^$#nQOWc8u@OY","+g}x;?C:.OgeuzjjC&}X*&BCG^O6xH'S",";`N_$(U/T{)n[F9kLWt1b@4_3?$[ZD7t","_BLb~D-]N7TTd9s*R&.'V*h1.j992In0","m+xFB[^g~1JiG]#>1c2V(/t{$O)GXZNv","?DsCRY^;w$MVgQQWs)3#&wv@d_QO?,Q9","yRHBo=lr^-O6KVicvevys|&Mr-u`XmS_","R^3,}X*&BCw]]TrM*aoeAD>;(qE^U'-,","VjQLY-/4o]=01,v>;Z,6XCT_@y-^7kIW","n1Y@,_+?$[vC*>`cZF0f?H,g`t>nv4a^","1'{4]BzD9MFZn0E@1x+4)B+ZFby__*WT","#5Xl^;9SLu(zreF5Zxa@Pzxv)p,4@2ZV","q0#`h#)b[@k^%|9H##d./^Hc{>5#3yww","dL~__z;dQ{/fuzi<Zt@g'31GMK`;brO5","eFpl]11N3*w=-,8cUQ%w48o]=0w^]>VY","=3j@`M)nZF6=IWl1U@(_'#"]

theorem decodedCase10Replay : traceChecks (caseDB NumericRows.tree units) (E107Base91.decode packet10) = true := by decide +kernel
#print axioms decodedCase10Replay
