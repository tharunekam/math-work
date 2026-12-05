"""Reconstruct every learned clause using only its ordered premise IDs, by backward binary resolution."""
import sys,json,gzip,hashlib,time
from pathlib import Path
from lex import build
Q=Path(__file__).resolve().parent
def bits(xs):
 pos=neg=0
 for l in xs:
  if l>0:pos|=1<<(l-1)
  else:neg|=1<<(-l-1)
 return pos,neg
def resolve(a,b):
 ap,an=a;bp,bn=b;plus=ap&bn;minus=an&bp;both=plus|minus
 if not both:return a,0
 p=1<<(both.bit_length()-1)
 if p&plus:return ((ap&~p)|bp,an|(bn&~p)),both.bit_count()
 return (ap|(bp&~p),(an&~p)|bn),both.bit_count()
def run(mode):
 data,_=build(mode);lines=data.decode().splitlines(); db={i:bits(map(int,l.split()[:-1])) for i,l in enumerate(lines[1:],1)};stats={'rows':0,'exact':0,'strict_subset':0,'differ':0,'updates':0,'nonunique':0,'missing':0,'literals_needed_to_restore':0,'max_complementary':0};orig=Q/(mode+'-optimized.lrat.gz');p=orig if orig.exists() else Q/(mode+'.lrat.gz');t=time.monotonic()
 for line in gzip.open(p,'rt'):
  ns=list(map(int,line.split()));i=ns[0];z=ns.index(0,1);cl=bits(ns[1:z]);hs=ns[z+1:-1];a=db[hs[-1]]
  for j in reversed(hs[:-1]):
   a,k=resolve(a,db[j]);stats['updates']+=1;stats['missing']+=k==0;stats['nonunique']+=k>1;stats['max_complementary']=max(stats['max_complementary'],k)
  stats['rows']+=1;stats['exact']+=a==cl;sub=(a[0]&~cl[0])==0 and (a[1]&~cl[1])==0;stats['strict_subset']+=sub and a!=cl;stats['differ']+=not sub;stats['literals_needed_to_restore']+=(cl[0]&~a[0]).bit_count()+(cl[1]&~a[1]).bit_count();db[i]=a
 stats['empty']=db[i]==(0,0);stats['trace_sha256']=hashlib.sha256(p.read_bytes()).hexdigest();stats['seconds']=round(time.monotonic()-t,3);print(mode,stats,flush=True);(Q/(mode+'-backward.json')).write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':
 for m in sys.argv[1:]:run(m)

