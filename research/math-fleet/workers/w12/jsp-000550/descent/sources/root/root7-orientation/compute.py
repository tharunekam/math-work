"""Recover the oriented genus-two ordinate at the same time as the four-edge character."""
from pathlib import Path
import json,ast,tempfile,subprocess,sys
H=Path(__file__).resolve().parent;R=H.parents[1];sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
B=R/'general/ratio2';control=json.loads((B/'twist7-certificate/final.json').read_text());src=(B/'twist7-certificate/good_flags.gp').read_text()
assert src.count('listput(ss,sig)')==1
src=src.replace('listput(ss,sig)','my(zz=30*sc^3*prod(ix=1,6,vh[ix])*if(t==opr,729,1),check=if(t==opr,9,9*t^6+32*t^5-100*t^3+32*t+36));if(zz^2!=check,error("signed ordinate"));my(zi=lift(zz.pol));if(type(zi)=="t_POL",if(poldegree(zi)>0,error("not over prime field"));zi=polcoef(zi,0));zi=lift(zi)%opr;listput(ss,[sig,zi])')
lo=src.index('for(k=1,#control,my(c=control[k]');hi=src.index('En=nfinit(p45);',lo)
src=src[:lo]+'''my(al=List());for(h=1,#cells,my(t=cells[h],s=OrbSigs(t));for(j=1,#s,if(s[j][1]==enc[1],listput(al,[t,s[j][2]]))));print("ORIENTED ",[opr,d,#oflags,Vec(al)]);}
'''+src[hi:]
table=[[p,dict(z)[13975888]] for p,d,n,z in control['good_flags']]
with tempfile.TemporaryDirectory() as raw:
 wd=Path(raw);f=wd/'orientation.gp';f.write_text('omasks=[13975888];orbparts='+str(table)+';\n'+src)
 files=[B/p for p in ('classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp')]+[f]
 a=subprocess.run([str(GP),'-fq','-s','420M',*files],cwd=wd,env=ENV,capture_output=True,timeout=1200)
 if a.returncode or a.stderr:raise RuntimeError(a.stderr[:1100])
 rows=[ast.literal_eval(l[9:])for l in a.stdout.decode().splitlines()if l.startswith('ORIENTED ')]
 assert len(rows)==len(table)
 print(json.dumps(rows,separators=(',',':')))
