"""Fresh all-center and full Sylow tables for six rational primes, including the common signed flag. No exploratory database."""
import ast,json,tempfile,subprocess,sys,itertools,collections
from pathlib import Path
H=Path(__file__).resolve().parent;R=H.parents[1];B=R/'general/ratio2';sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
ref=(B/'twist7-certificate/replay.py').read_text();ns={'defaultdict':collections.defaultdict};exec(ref[ref.index('def center(p)'):ref.index('def parse_rationals')],ns);G=ns['Group'];primes=[37,53,59,83,823,1223]
gcode=(H/'compute.py').read_text();env={'__file__':str(H/'compute.py')};exec(gcode[:gcode.index('with tempfile.TemporaryDirectory()')],env)
cs={p:ns['center'](p)for p in primes}
V=[tuple(v)for v in json.loads((H/'prime829.json').read_text())['survivors']];W=[tuple(a+3*h for a,h in zip((2,0,1,1),bits))for bits in itertools.product(range(3),repeat=4)]
with tempfile.TemporaryDirectory() as tmp:
 wd=Path(tmp)
 def gp(fs):
  a=subprocess.run([str(GP),'-fq','-s','450M',*fs],cwd=wd,env=ENV,capture_output=True,timeout=1800);assert not a.stderr and not a.returncode,a.stderr[:900];return a.stdout.decode().splitlines()
 def unpack(lines,pref):return [ast.literal_eval(l[len(pref):])for l in lines if l.startswith(pref)]
 f=wd/'setup.gp';f.write_text('extraloc=Map();\n'+'\n'.join('mapput(extraloc,'+str(p)+','+str([list(k)for k in cs[p]])+');'for p in primes))
 tabs={};raw={}
 for q,m,vs in [(2,16,V),(3,9,W)]:
  pre=wd/'prime.gp';pre.write_text('jprime='+str(q)+';\n');rows=unpack(gp([f,pre,B/'twist4-certificate/good_group.gp']),'JGROUP ');assert [u[0]for u in rows]==primes
  for p,card,co,o,l,gs,points in rows:
   gg=G(o,l);assert gg.size*co==card and co%q and all(x==q for x in __import__('sympy').factorint(gg.size))
   rr=gg.quotient(m);L={(t,z):rr[j]for t,z,j in points};assert set(map(tuple,cs[p]))==set(L)
   tabs[p,q]=gg.images(gs,rr,vs),L;raw[p,q]=[card,co,o,l,gs,points]
 f=wd/'sign.gp';f.write_text('omasks=[13975888];orbparts='+str([[p,sorted({t for t,z in cs[p]})]for p in primes])+';\n'+env['src'])
 signed=unpack(gp([*[B/k for k in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']],f]),'ORIENTED ');assert len(signed)==len(primes)
 globalset=set(itertools.product(V,W));positive=set(globalset);st=[];evidence=[]
 for p,_,_,sg in signed:
  (m2,l2),(m3,l3)=tabs[p,2],tabs[p,3];sc=set(map(tuple,cs[p]))&set(map(tuple,sg));allowed={(l2[k],l3[k])for k in sc}
  pre=len(globalset);globalset={(v,w)for v,w in globalset if (m2[v],m3[w])in allowed};st.append([p,pre,len(globalset)])
  true=(8*pow(7,-1,p)%p,-822*pow(343,-1,p)%p);assert true in sc;positive={(v,w)for v,w in positive if (m2[v],m3[w])==(l2[true],l3[true])};assert positive and positive<=globalset
  evidence.append(dict(prime=p,jacobian2=raw[p,2],jacobian3=raw[p,3],signed=sg,joined=sorted(sc)))
 assert {w for v,w in globalset}=={(2,0,1,7)}
 print(json.dumps(dict(stages=st,survivors=sorted(globalset),overlap=sorted(positive),mod72=[2,0,1,70],tables=evidence,original_solved=False),separators=(',',':')))
