import json,math,gzip
from pathlib import Path
P=Path(__file__).parent;K=18;M=(1<<K)-1;L=4599;H=M//L
z=json.loads((P/'eighteen-projection-data.json').read_text())
ok=lambda d,n:int(z[str(n)]['good_bits'],16)>>(d%((1<<n)-1))&1
rows=[list(map(int,l.split())) for l in gzip.decompress((P/'census18_rows.txt.gz').read_bytes()).decode().splitlines()]
assert len(rows)==1209 and sorted({v[0] for v in rows})==[v[0] for v in rows]
a=[d for d in range(L) if ok(d,6) and ok(d,9)]
orb=lambda d,m:[(d<<i)%m for i in range(K)]
seeds=sorted({min(orb(d,L)) for d in a});assert len(seeds)==45 and len(a)==810
norm=[0]*L
for d in a:
 s=min(orb(d,L));j=orb(d,L).index(s);norm[d]=K*seeds.index(s)+j
pos=[5,13,17,241,257,1279,12101,12605,20165,43861,46261,52429,131071]
posfull={x for d in pos for x in orb(d,M)};assert len(posfull)==234
mark={}
for i,(d,v,*_) in enumerate(rows):
 assert v==min(orb(pow(d,-1,M),M))
 for w in (d,pow(d,-1,M)):
  for k,u in enumerate(orb(w,M)):
   assert u==(d<<k)%M or (u*d)%M==1<<k
   mark.setdefault(u,i*K+k)
lt=[];hpos=[];count=[0,0,0]
for s in seeds:
 v=[]
 for j in range(H):
  e=s+j*L
  if math.gcd(e,M)!=1:c=0;count[0]+=1
  elif e in posfull:c=0;count[1]+=1;hpos.append(e)
  else:c=mark[e];count[2]+=1
  v.append(c)
 lt.append(v)
assert len(hpos)==13 and sorted({min(orb(h,M)) for h in hpos})==pos
assert set(range(len(rows)))=={v//K for i,s in enumerate(seeds) for j,v in enumerate(lt[i]) if (u:=s+L*j) not in posfull and math.gcd(u,M)==1}
pack=lambda a,k:hex(sum(int(x)<<(i*k) for i,x in enumerate(a)))
op='set_option maxRecDepth 14000 in\nset_option maxHeartbeats 8000000 in\n'
B=['import OMAStatements.S_oeis_a401119\nimport Mathlib\n\nnamespace MathFleet.W23.A401119\n\nopen OMA.S_oeis_a401119',
f"""def packed18BitTable : ℕ := {pack([r[0] for r in rows],18)}

def eighteenReferenceExponent (i:ℕ) : ℕ := (packed18BitTable >>> (18*i))%262144

def eighteenProjectedSeed (i:ℕ) : ℕ := ({pack(seeds,13)} >>> (13*i))%8192

def eighteenNormCode (u:ℕ) : ℕ := ({pack(norm,10)} >>> (10*u))%1024

def eighteenLiftWord : ℕ → ℕ
"""+'\n'.join(f'  | {i} => {pack(row,15)}' for i,row in enumerate(lt))+'\n  | _ => 0',
f"""def eighteenLiftCode (i j : ℕ) : ℕ := (eighteenLiftWord i >>> (15*j))%32768

def eighteenNormalizedPositive : Finset ℕ := ([{','.join(map(str,hpos))}]:List ℕ).toFinset

def eighteenSurvivingOrbits : Finset (Finset ℕ) := eighteenNormalizedPositive.image (orbit 18)

theorem eighteen_survivor_count : eighteenSurvivingOrbits.card=13 := by decide +kernel

def eighteenRestrict (u:ℕ) : Bool := eighteenSixGoodBit (u%63) && eighteenNineGoodBit (u%511)

def eighteenNormalizeCheck (u:ℕ) : Bool :=
  if eighteenRestrict u then
    let c:=eighteenNormCode u
    decide (c/18<45 ∧ (2^(c%18)*u)%4599=eighteenProjectedSeed (c/18))
  else true

{op}theorem eighteen_normalization_table : (List.range 4599).all eighteenNormalizeCheck=true := by decide +kernel

def eighteenLiftCheck (e c:ℕ) : Bool :=
  if e∈eighteenNormalizedPositive ∨ Nat.gcd e 262143≠1 then true else
  let r:=eighteenReferenceExponent (c/18)
  decide (c/18<1209 ∧ e≠0 ∧ r≠0 ∧ (e=(2^(c%18)*r)%262143 ∨ (e*r)%262143=2^(c%18)))

{op}theorem eighteen_lift_table :
    (List.range 45).all (fun i => (List.range 57).all (fun j =>
      eighteenLiftCheck (eighteenProjectedSeed i+4599*j) (eighteenLiftCode i j)))=true := by decide +kernel
"""]
s=(P.parent/'audit_claims/n20/TwentyCRT.lean.in').read_text()
def edit(s):
 for i,j in [('twenty','eighteen'),('1048575','262143'),('1299','1209'),('5115','4599'),('205','57'),('20','18')]:
  if i=='20':
   import re;s=re.sub(r'(?<![0-9])20(?![0-9])','18',s)
  else:s=s.replace(i,j)
 return s.replace('eighteenRefExponent','eighteenReferenceExponent').replace('<13','<45').replace('< 13','< 45')
a=s.index('theorem twenty_modular_seed');b=s.index('def twentyPositiveLift',a)
v=edit(s[a:b]).replace('tenGoodBit (d%1023)=true','eighteenSixGoodBit (d%63)=true').replace('d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14','eighteenNineGoodBit (d%511)=true').replace('eighteenChartNormCode','eighteenNormCode').replace('eighteenChartRestrict','eighteenRestrict').replace('h15','h511').replace('%15','%511').replace('15∣','511∣').replace('h1023','h63').replace('%1023','%63').replace('1023∣','63∣').replace('tenGoodBit','eighteenSixGoodBit').replace('decide_eq_true_eq.mpr (by simpa only [h511] using h4)','(congrArg eighteenNineGoodBit h511).trans h4')
B.append(v.strip())
a=s.index('theorem twenty_lift_alternatives');b=s.index('end MathFleet',a)
v=edit(s[a:b]).replace('eighteenPositiveLift e','e∈eighteenNormalizedPositive').replace('e=983039 ∨ e=1057 ∨ e=370027','e∈eighteenNormalizedPositive').replace('tenGoodBit (d%1023)=true','eighteenSixGoodBit (d%63)=true').replace('d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14','eighteenNineGoodBit (d%511)=true')
B.append(v.strip())
B.append("""theorem eighteen_pointwise_from_certificates {d:ℕ}
    (hd:d∈(Finset.Icc 1 (2^18-2)).filter (fun u=>Nat.gcd u (2^18-1)=1 ∧ diffUnif 18 u=4))
    (h6:eighteenSixGoodBit (d%63)=true) (h9:eighteenNineGoodBit (d%511)=true)
    (H:∀ i<1209,6 ≤ diffUnif 18 (eighteenReferenceExponent i)) :
    orbit 18 d∈eighteenSurvivingOrbits := by
  obtain ⟨hr,hc,hfour⟩:=Finset.mem_filter.mp hd
  obtain ⟨e,he,hp|⟨i,hi,k,hk,he0,hr0,hs⟩⟩:=eighteen_normalized_lift_coverage h6 h9 hc
  · exact Finset.mem_image.mpr ⟨e,hp,orbit_eq_of_mem (by decide : 0<18) he⟩
  · have ht:=diffUnif_eq_of_frobenius_or_inverse_residue (t:=18) (by decide) he0 hr0 hk hs
    have hsame:=diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 18) hc (Finset.mem_Icc.mp hr).1 he
    have hbad:=H i hi
    omega

theorem eighteen_upper_from_certificates
    (H:∀ i<1209,6 ≤ diffUnif 18 (eighteenReferenceExponent i)) : a 18 ≤ 13 := by
  classical
  let S:=(Finset.Icc 1 (2^18-2)).filter (fun u => Nat.gcd u (2^18-1)=1 ∧ diffUnif 18 u=4)
  have ht:S.image (orbit 18) ⊆ eighteenSurvivingOrbits := by
    intro C hC
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hC
    obtain ⟨hr,hc,hfour⟩:=Finset.mem_filter.mp hd
    obtain ⟨h6,h9⟩:=eighteen_six_nine_projection (by decide : 18≠0) (dvd_refl 18)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1) hc hfour.le
    exact eighteen_pointwise_from_certificates hd h6 h9 H
  change (S.image (orbit 18)).card≤13
  exact (Finset.card_le_card ht).trans_eq eighteen_survivor_count""")
B+=['end MathFleet.W23.A401119']
(P/'EighteenChart.lean').write_text('\n\n'.join(B)+'\n')
ss=(P/'pack147.py').read_text().replace("'root_cubic/EighteenProjection.lean'","'root_cubic/ref82/FiberScaling.lean','root_cubic/EighteenProjection.lean','root_cubic/EighteenChart.lean'").replace("visit('eighteen_six_nine_projection')","visit('eighteen_upper_from_certificates')").replace("/'147'","/'148'").replace("['EighteenSmallField','EighteenSmallPacked','EighteenSmallCollisions','EighteenProjection']","['EighteenChartInputs','EighteenChartTable','EighteenChartField','EighteenChart']")
(P/'pack148.py').write_text(ss)
print('normalized affine lifts',len(seeds),H,count,'positive',hpos)
