"""Exact finite certificate for principalization: two or more maximal minors with gcd one."""
from pathlib import Path
import hashlib,json,math,sys,subprocess,tempfile
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent));from replay_ratio2 import LANE,GP,ENV,sha
D=LANE/'search2/ratio2-steinberg-arithmetic/projected-units';rfile=D/'divisor_rows.jsonl'
rs=[json.loads(l) for l in rfile.read_text().splitlines()];i=next(i for i,v in enumerate(rs) if v[:2]==[4877,1]);j=next(i for i,v in enumerate(rs) if v[:2]==[4679,18]);assert rs[i][3]==rs[j][3]
ms=json.loads((P/'coprime_minors.json').read_text());qs=[x['omit_columns_0_based'] for x in ms]
assert all(len(q)==len(set(q))==19 and all(0<=v<589 for v in q) for q in qs)
s='rows=readvec("divisor_rows.jsonl"); M=matrix(570,589); ii=0;\n'
s+='for(j=1,#rows,if(j=='+str(i+1)+',next);ii++;my(row=rows[j][4]);for(k=1,#row,M[ii,row[k][1]+1]=row[k][2]));\n'
s+='if(ii!=570,error("rows"));\n'
for q in qs:
 s+='piv=setminus([1..589],'+str([j+1 for j in q])+');print(abs(matdet(vecextract(M,[1..570],piv))));\n'
r=subprocess.run([str(GP),'-fq','-s','256M'],input=s.encode(),cwd=D,env=ENV,capture_output=True,timeout=1200)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr[:500])
vals=[int(x) for x in r.stdout.splitlines()];assert vals==[x['predicted_absolute_determinant'] for x in ms] and math.gcd(*vals)==1
print(json.dumps(dict(valuation_table_sha256=sha(rfile),rows_after_one_exact_duplicate=570,principal_columns=589,absolute_maximal_minors=vals,gcd_of_displayed_minors=1,subgroup_index_in_duplicate_coordinate_hyperplane=1,individual_primes_principal_mod_S=569,remaining_two_product_principal_mod_S=True,full_class_group_computed=False),indent=2))
