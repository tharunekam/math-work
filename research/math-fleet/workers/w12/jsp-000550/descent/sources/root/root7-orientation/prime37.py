"""From all original center residues at 37, reconstruct the signed half and Jacobian quotient tests."""
from pathlib import Path
import json,subprocess,sys,tempfile,ast,collections
H=Path(__file__).resolve().parent;R=H.parents[1];sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
B=R/'general/ratio2';p=37;d=json.loads((B/'twist7-certificate/final.json').read_text());s=(B/'twist7-certificate/replay.py').read_text();ns={'defaultdict':collections.defaultdict};exec(s[s.index('def center(p)'):s.index('def parse_rationals')],ns)
cs=ns['center'](p);V=[(tuple(a),tuple(b))for a,b in d['survivors']]
with tempfile.TemporaryDirectory() as temp:
 wd=Path(temp);c=wd/'centers.gp';c.write_text('extraloc=Map();mapput(extraloc,37,'+str([list(z)for z in cs])+');\n')
 def gp(files):
  u=subprocess.run([str(GP),'-fq','-s','320M',*files],env=ENV,cwd=wd,capture_output=True);assert not u.stderr and not u.returncode,u.stderr[:420];return u.stdout.decode().splitlines()
 tab=[]
 for mod,q,k in [(8,2,0),(3,3,1)]:
  pre=wd/'prime.gp';pre.write_text('jprime='+str(q)+';\n')
  row,=[ast.literal_eval(a[7:])for a in gp([pre,c,B/'twist4-certificate/good_group.gp']) if a.startswith('JGROUP ')]
  _,order,co,ords,rels,gs,pts=row;G=ns['Group'](ords,rels);assert G.size*co==order and co%q;rep=G.quotient(mod);tab.append([G.images(gs,rep,[v[k]for v in V]),{(t,z):rep[h]for t,z,h in pts}]);assert set(map(tuple,cs))==set(tab[-1][1])
 # Rebuild the full all-directions oriented test from exactly the same coefficient/field sources.
 ref=(H/'compute.py').read_text();ref=ref[:ref.index('with tempfile.TemporaryDirectory()')];x={'__file__':str(H/'compute.py')};exec(ref,x);gpfile=wd/'signed.gp';gpfile.write_text('omasks=[13975888];orbparts=[[37,[0..37]]];\n'+x['src'])
 rr,=[ast.literal_eval(a[9:]) for a in gp([*[B/k for k in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']],gpfile]) if a.startswith('ORIENTED ')]
 good=set(map(tuple,rr[3]));ans=[]
 for v,w in V:
  (m,a),(n,b)=tab;bef={u for u in a if a[u]==m[v] and b[u]==n[w]};ans.append([list(v),list(w),sorted(bef),sorted(bef&good)])
 assert [len(a[3])for a in ans]==[0,1,0,1] and [8*pow(7,-1,p)%p,-822*pow(343,-1,p)%p] in [list(y)for y in ans[-1][3]]
 print(json.dumps(dict(prime=p,center_candidates=cs,signed_half_candidates=sorted(good),comparisons=ans,original_solved=False),separators=(',',':')))
