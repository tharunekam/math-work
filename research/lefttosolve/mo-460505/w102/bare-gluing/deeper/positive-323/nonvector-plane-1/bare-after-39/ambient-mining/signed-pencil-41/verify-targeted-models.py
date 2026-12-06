from pathlib import Path
import hashlib,json,subprocess,sys
if len(sys.argv)!=4:raise SystemExit("Usage: python verify-targeted-models.py RUN_DIRECTORY CONDITIONAL_DATA OUTPUT_JSON")
work=Path(sys.argv[1]).resolve();d=Path(sys.argv[2]).resolve()
study=Path(__file__).resolve().parent.parents[3]
src=study/'short-domain/direction-33-native/aperiodic-optional/class-expansion/all-vector-190/scalar-nonnative.cpp'
base=src.read_bytes()
assert hashlib.sha256(base).hexdigest()=='f98d0753dbea6c55a194aed6ddb9af089fd094789a4f57f9e2f503de9e43c559'
s=base.decode().replace("   bool intersects=false;","   if(find(pts.begin(),pts.end(),41)==pts.end()||find(pts.begin(),pts.end(),1170)==pts.end())return;\n   ++spans;\n   bool intersects=false;")
s=s.replace(" auto visit=",''' int spans=0;ofstream literal(out+".rows");
 for(int e:{41,1141,1211}){given[e]=1170;nonshort[e]=true;}nonshort[rep3[1170]]=true;
 auto visit=''')
s=s.replace("nvalid++;for(int a=0;",'''nvalid++;
 vector<int> signedTable;for(int a=0;a<13;a++)signedTable.push_back(n*axes[a]+pts[T[a]]);
 sort(signedTable.begin(),signedTable.end());for(int cell:signedTable)literal<<cell<<' ';literal<<'\\n';
 for(int a=0;''')
s=s.replace(" if(idx!=925771"," if(spans!=121)throw runtime_error(\"incorrect total projective quotient\");\n if(idx!=925771")
cpp=d/'scalar-target.cpp'; cpp.write_text(s)
cmd=['g++','-O0','-std=c++17','-Wall','-Wextra','-Werror',str(cpp),'-o',str(d/'scalar-target')];subprocess.run(cmd,check=True)
out=d/'scalar';subprocess.run([str(d/'scalar-target'),str(d),'0','925771',str(out),str(work/'augmented.groups'),str(d/'signed-rules.txt')],check=True)
ref=json.loads((d/'targeted-receipt.json').read_bytes())
def add(a,b):
 out=0
 for k in (1,3,9,27,81,243,729):out+=((a//k+b//k)%3)*k
 return out
def rep(a):return min(a,add(a,a))
tables=[list(map(int,l.split())) for l in (d/'templates.txt').read_text().splitlines()]
axes=[i for i in range(1,27) if i==rep(i)];expected=[]
for r in ref['nonnative_hosts']:
 pts=[0]
 for j in range(1,27):
  step=1 if j%3 else 3 if j%9 else 9
  pts.append(add(pts[j-step],r['basis'][{1:0,3:1,9:2}[step]]))
 for i in r['template_ids']:
  expected.append(tuple(sorted(2187*rep(pts[a])+pts[t] for a,t in zip(axes,tables[i]))))
observed=[tuple(map(int,l.split())) for l in out.with_suffix('.rows').read_text().splitlines()]
assert len(expected)==len(set(expected))==len(observed)==len(set(observed))==1542 and set(observed)==set(expected)
new=json.loads(out.with_suffix('.json').read_bytes());old=ref['nonnative_census']
assert all(v==old[k] for k,v in new.items())
assert out.with_suffix('.bin').read_bytes()==(d/'target.bin').read_bytes()
dig=lambda s:hashlib.sha256(s).hexdigest()
ans={'specimen':323,'primary':[41,1170],'enumeration':'physically distinct quotient-basis traversal vs RREF; exact global signed assignments compared table-by-table', 'scalar_source_sha256':dig(base),'instrumented_source_sha256':dig(cpp.read_bytes()),'stats':new,'exact_physical_template_set_sha256':dig(json.dumps(sorted(observed),separators=(',',':')).encode()),'input_rref_receipt_sha256':dig((d/'targeted-receipt.json').read_bytes())}
Path(sys.argv[3]).write_text(json.dumps(ans,separators=(',',':'))+'\n');print(ans)
