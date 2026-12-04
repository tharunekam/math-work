from pathlib import Path
from math import gcd
from collections import defaultdict
import json
P=Path(__file__).parent
n=12;M=2**n-1
def fieldmul(x,y,red):
 a=0
 while y:
  if y&1:a^=x
  x<<=1
  if x>>n:x^=(1<<n)|red
  y>>=1
 return a
def pw(x,e,red):
 y=1
 while e:
  if e&1:y=fieldmul(y,x,red)
  x=fieldmul(x,x,red);e//=2
 return y
ps=[3,5,7,13]
red=next(k for k in range(1,4096,2) if pw(2,M,k)==1 and all(pw(2,M//p,k)!=1 for p in ps))
ts=[pw(pw(2,M//p,red)^1,M-1,red) for p in ps]
rows=[]
for r in [1,11,17,19,37,41,67,97,137]:
 lookup=defaultdict(list)
 for x in range(0,1<<n,2):
  b=pw(x,r,red)^pw(x^1,r,red); lookup[b].append(x)
  if len(lookup[b])==3:
   rows.append((r,b,lookup[b]));break
assert len(rows)==9
ys=['import OMAStatements.S_oeis_a401119\nimport Mathlib\n\nnamespace MathFleet.W23.A401119\n\nopen OMA.S_oeis_a401119']
ys.append(f"""def cubicTwelveBadRows : List (ℕ × ℕ × List ℕ) :=
  [{','.join(f'({d},{b},[{",".join(map(str,x))}])' for d,b,x in rows)}]

def cubicTwelveBad : Finset ℕ := (cubicTwelveBadRows.map Prod.fst).toFinset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem cubic_twelve_packed_model : ∃ z : GaloisField 2 12, z^12=packedValue z 12 {red} ∧
    Function.Bijective (fun a : Fin (2^12) => packedValue z 12 a.val) := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=12) (red:={red}) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 12) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^12-1:ℕ)≠0)
    have he : (2^12-1:ℕ).primeFactors={{3,5,7,13}} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
"""+'\n'.join(f'    · exact ⟨{y},by decide +kernel⟩' for y in ts)+')\n  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩')
ys.append(f"""set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem cubic_twelve_small_checks : cubicTwelveBadRows.all (fun p =>
    packedCollisionCheck 12 {red} 12 p.1 p.2.1 p.2.2)=true := by decide +kernel

theorem cubic_twelve_small_exclusion {{r : ℕ}} (hr:r ∈ cubicTwelveBad) : 4 < diffUnif 12 r := by
  obtain ⟨z,hz,hbij⟩:=cubic_twelve_packed_model
  obtain ⟨p,hp,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
  have h:=packed_collision_six z (by decide : 0 < 12) hz hbij.1 p.2.2
    (List.all_eq_true.mp cubic_twelve_small_checks p hp)
  rw [←he]
  exact lt_of_lt_of_le (by decide : 4 < 6) h

theorem cubic_twelve_bad_units : ∀ r ∈ cubicTwelveBad, 0 < r ∧ Nat.gcd r 4095=1 := by decide +kernel

def cubicTwelveIndexCover (a b:ℕ) : Prop :=
  let w:=1+2^a+2^b
  Nat.gcd w (2^36-1)=1 → w%4095 ∈ cubicThirtySixTwelve ∨
    (w%4095 ≠ 0 ∧ w%4095 ∈ cubicTwelveBad.biUnion (orbit 12))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem cubic_twelve_index_cases : ∀ i j : Fin 36, cubicTwelveIndexCover i.val j.val := by
  unfold cubicTwelveIndexCover
  decide +kernel

theorem cubic_twelve_sparse_projection {{a b : ℕ}} (ha:a<36) (hb:b<36)
    (hc:Nat.gcd (1+2^a+2^b) (2^36-1)=1) (hf:diffUnif 36 (1+2^a+2^b)=4) :
    (1+2^a+2^b)%4095 ∈ cubicThirtySixTwelve := by
  let w:=1+2^a+2^b
  have hh:=cubic_twelve_index_cases ⟨a,ha⟩ ⟨b,hb⟩
  change Nat.gcd w (2^36-1)=1 → w%4095 ∈ cubicThirtySixTwelve ∨
    (w%4095≠0 ∧ w%4095 ∈ cubicTwelveBad.biUnion (orbit 12)) at hh
  rcases hh hc with e|⟨hp,e⟩
  · exact e
  · obtain ⟨r,hr,horb⟩:=Finset.mem_biUnion.mp e
    obtain ⟨hrp,hrc⟩:=cubic_twelve_bad_units r hr
    have hbad:=cubic_twelve_small_exclusion hr
    have hrot:=diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 12) hrc hrp horb
    have hle:=diffUnif_subfield_mod_le (by decide : 12≠0) (by decide : 36≠0)
      (by decide) w (by dsimp [w];omega) hp
    change diffUnif 12 (w%4095)≤diffUnif 36 w at hle
    change diffUnif 36 w=4 at hf
    omega""")
src=(P/'CubicThirtySixComplete.lean').read_text()
a=src.index('theorem admissible_cubic_at_thirtysix_aux');ss=src[a:src.index('end MathFleet',a)]
i=ss.index('  have hw12');j=ss.index('  have cover',i)
ss=ss[:i]+'''  have hw12:=cubic_twelve_sparse_projection (a:=j-i) (b:=k-i) (by omega) (by omega) hwcop hwfour
'''+ss[j:]
ys+=[ss,'end MathFleet.W23.A401119']
(P/'CubicThirtySixSparse.lean').write_text('\n\n'.join(ys)+'\n')
out=(P/'pack83.py').read_text().replace("'root_cubic/CubicThirtySixComplete.lean'","'root_cubic/CubicThirtySixSparse.lean'").replace("/'83'","/'142'").replace("['ThirtySixTransport','ThirtySixProjection','ThirtySixWord','ThirtySixComplete']","['SparseCubicField','SparseCubicArithmetic','SparseCubicChecks','CubicThirtySixSparse']")
(P/'pack142.py').write_text(out)
print(red,rows,ts)
