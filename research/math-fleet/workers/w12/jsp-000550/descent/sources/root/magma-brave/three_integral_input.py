from pathlib import Path
import json
p=Path(__file__).resolve().parent
d=p.parents[1]/'general/ratio2/matching-points';original=(d/'point_search_8404992.m').read_text();header=original.split('cc := [')[0]
rows=[header,'SetClassGroupBounds("GRH");','''function searchcover(mask,cc)
 assert &and[ IsIntegral(c): c in cc ]; M:=GenusOneModel(2,[cc[6-i]:i in [1..5]]); assert Discriminant(M) ne 0;
 H:=HyperellipticCurve(M); print "START verified mask", mask;
 time pts:=RationalPoints(H:Bound:=2,DenominatorBound:=6,NPrimes:=40);
 print "RESULT mask and points",mask,pts; return #pts;
end function;''']
vs=json.loads((d/'integral_quartics.json').read_text());assert len(vs)==3
for v in vs:
 data=v['integral_coefficients_power_basis'];assert len(data)==5 and all(len(a)==15 and d>0 for d,a in data)
 c='['+',\n'.join('cK('+str(a)+','+str(d)+')' for d,a in data)+']'
 rows.append('count := searchcover('+str(v['mask'])+','+c+');')
(p/'two-integral-three.m').write_text('\n'.join(rows)+'\n')
