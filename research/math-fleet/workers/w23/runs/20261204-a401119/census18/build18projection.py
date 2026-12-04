import json,sys
from pathlib import Path
from math import gcd
from collections import defaultdict
P=Path(__file__).parent
def mul(x,y,n,r):
 v=0
 while y:
  if y&1:v^=x
  x*=2
  if x>>n:x^=2**n|r
  y//=2
 return v
def pw(x,e,n,r):
 y=1
 while e:
  if e&1:y=mul(y,x,n,r)
  e//=2;x=mul(x,x,n,r)
 return y
OPT='set_option maxRecDepth 10000 in\nset_option maxHeartbeats 5500000 in\n'
ys=['import OMAStatements.S_oeis_a401119\nimport Mathlib\n\nnamespace MathFleet.W23.A401119\n\nopen OMA.S_oeis_a401119']
alltabs={}
for n,red,ps,tag in [(6,3,[3,7],'Six'),(9,17,[7,73],'Nine')]:
 M=2**n-1; rot=lambda x,k: (x<<k)%M; reps=sorted({min(rot(d,k) for k in range(n)) for d in range(1,M) if gcd(d,M)==1})
 rows=[];good=[]
 for d in reps:
  vals=defaultdict(list)
  for x in range(0,M+1,2):
   b=pw(x,d,n,red)^pw(x^1,d,n,red)
   vals[b].append(x)
   if len(vals[b])==3:rows.append((d,b,vals[b]));break
  else:good.append(d)
 bits=sum(1<<rot(d,k) for d in good for k in range(n))
 goods={r for r in range(M) if bits>>r&1}
 neg={rot(d,k):(d,k) for d,_,_ in rows for k in range(n)}
 assert sorted(set(neg)|goods)==[r for r in range(M) if gcd(r,M)==1] and not set(neg)&goods
 ts=[pw(pw(2,M//p,n,red)^1,M-1,n,red) for p in ps]
 assert all(mul(t,pw(2,M//p,n,red)^1,n,red)==1 for p,t in zip(ps,ts))
 alltabs[n]=dict(good=good,good_bits=hex(bits),bad=rows,modulus=M,model_red=red)
 names=f'eighteen{tag}Rows';bad=f'eighteen{tag}Bad';bit=f'eighteen{tag}GoodBit';num=n
 ys+=[f"""def {names} : List (ℕ × ℕ × List ℕ) :=
  [{','.join(f'({d},{b},[{",".join(map(str,x))}])' for d,b,x in rows)}]

def {bad} : Finset ℕ := ({names}.map Prod.fst).toFinset

def {bit} (u:ℕ) : Bool := ({bits}:ℕ).testBit u"""]
 ys+=[OPT+f"""theorem eighteen_model_{n} : ∃ z : GaloisField 2 {n}, z^{n}=packedValue z {n} {red} ∧
    Function.Bijective (fun a:Fin (2^{n})=>packedValue z {n} a.val) := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:={n}) (red:={red}) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ {n}) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^{n}-1:ℕ)≠0)
    have he : (2^{n}-1:ℕ).primeFactors={{{','.join(map(str,ps))}}} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with {'|'.join('rfl' for _ in ps)}
"""+'\n'.join(f'    · exact ⟨{t},by decide +kernel⟩' for t in ts)+')\n  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩']
 ys+=[OPT+f"""theorem eighteen_{n}_collision_checks : {names}.all (fun p =>
    packedCollisionCheck {n} {red} {n} p.1 p.2.1 p.2.2)=true := by decide +kernel

theorem eighteen_{n}_collision_bound {{r:ℕ}} (hr:r∈{bad}) : 4 < diffUnif {n} r := by
  obtain ⟨z,hz,hbij⟩:=eighteen_model_{n}
  obtain ⟨p,hp,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
  have h:=packed_collision_six z (by decide : 0 < {n}) hz hbij.1 p.2.2
    (List.all_eq_true.mp eighteen_{n}_collision_checks p hp)
  rw [←he]
  exact lt_of_lt_of_le (by decide : 4 < 6) h

theorem eighteen_{n}_bad_coprime : ∀ r∈{bad}, 0 < r ∧ Nat.gcd r {M}=1 := by decide +kernel

{OPT}theorem eighteen_{n}_residue_chart : ∀ u:Fin {M}, Nat.gcd u.val {M}=1 →
    {bit} u.val=true ∨ u.val∈{bad}.biUnion (orbit {n}) := by decide +kernel

theorem eighteen_{n}_universal_restriction {{n d:ℕ}} (hn:n≠0) (hD:{n}∣n)
    (hd:d≠0) (hc:Nat.gcd d (2^n-1)=1) (hδ:diffUnif n d≤4) : {bit} (d%{M})=true := by
  let u:=d%{M}
  obtain ⟨hr,hu⟩:=subfield_unit_residue (by decide : 2 ≤ {n}) hD hc
  change Nat.gcd u {M}=1 at hu
  have hpos : d%{M}≠0:=Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  have hx:=eighteen_{n}_residue_chart ⟨u,Nat.mod_lt _ (by decide)⟩ hu
  rcases hx with hy|hy
  · exact hy
  · obtain ⟨r,hb,hrot⟩:=Finset.mem_biUnion.mp hy
    obtain ⟨hrp,hrc⟩:=eighteen_{n}_bad_coprime r hb
    have hh:=diffUnif_eq_of_mem_orbit (by decide : 2 ≤ {n}) hrc hrp hrot
    have he:=eighteen_{n}_collision_bound hb
    have hle:=diffUnif_subfield_mod_le (by decide : {n}≠0) hn hD d hd hpos
    change diffUnif {n} u ≤ diffUnif n d at hle
    change diffUnif {n} u = diffUnif {n} r at hh
    omega"""]
ys+=["""theorem eighteen_six_nine_projection {n d:ℕ} (hn:n≠0) (hD:18∣n) (hd:d≠0)
    (hc:Nat.gcd d (2^n-1)=1) (hδ:diffUnif n d≤4) :
    eighteenSixGoodBit (d%63)=true ∧ eighteenNineGoodBit (d%511)=true :=
  ⟨eighteen_6_universal_restriction hn (dvd_trans (by decide : 6∣18) hD) hd hc hδ,
    eighteen_9_universal_restriction hn (dvd_trans (by decide : 9∣18) hD) hd hc hδ⟩""",
'end MathFleet.W23.A401119']
(P/'EighteenProjection.lean').write_text('\n\n'.join(ys)+'\n')
(P/'eighteen-projection-data.json').write_text(json.dumps(alltabs,indent=2)+'\n')
s=(P/'pack83.py').read_text().replace("'root_cubic/CubicThirtySixComplete.lean'","'root_cubic/ref82/Orbit.lean','root_cubic/EighteenProjection.lean'").replace("visit('only_bracken_cubic_at_thirtysix')","visit('eighteen_six_nine_projection')").replace("/'83'","/'147'").replace("['ThirtySixTransport','ThirtySixProjection','ThirtySixWord','ThirtySixComplete']","['EighteenSmallField','EighteenSmallPacked','EighteenSmallCollisions','EighteenProjection']")
(P/'pack147.py').write_text(s)
print([(i,len(v['good']),len(v['bad'])) for i,v in alltabs.items()])
