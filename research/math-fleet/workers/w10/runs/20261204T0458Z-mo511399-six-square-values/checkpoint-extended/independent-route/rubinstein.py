from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import re,gzip,hashlib,csv,json,sys,time
from cremona_generators import add,scaled,visit
from gcd_cliques import compute

def point_list(st):
 matches=re.findall(r'\[(-?\d+(?:/\d+)?),(-?\d+(?:/\d+)?)\]',st)
 assert '['+','.join('['+x+','+y+']' for x,y in matches)+']'==st
 return [(F(x),F(y)) for x,y in matches]

def run(path,radius,bitcap):
 bts=path.read_bytes();raw=gzip.decompress(bts);stats=Counter();models={};t=time.monotonic()
 for row in csv.DictReader(raw.decode().splitlines(),delimiter='\t'):
  a1,a2,a3,a4,a6=json.loads(row['a_invs']);B=a1*a1+4*a2;C=8*(a1*a3+2*a4);D=16*(a3*a3+4*a6);rank=int(row['rank']);stats[f'rank_{rank}']+=1
  def ps(st):return [(4*x,4*(2*y+a1*x+a3)) for x,y in point_list(st)]
  gens,tor=ps(row['generators']),ps(row['torsion_generators']);assert len(gens)==rank;assert all(y*y==x*(x*(x+B)+C)+D for x,y in gens+tor)
  k=int(row['torsion'].split('x')[0].split('/')[1]);t1=tor[1];t2=scaled(tor[0],k//2,B,C);t3=add(t1,t2,B,C);assert all(p and p[1]==0 for p in [t1,t2,t3]);assert len({t1[0],t2[0],t3[0]})==3
  pts=visit(gens,radius,B,C,[scaled(tor[0],j,B,C) for j in range(k//2)],[None,t1,t2,t3],bitcap);stats['points']+=len(pts)
  report=compute([],pts,roots=[t1[0],t2[0],t3[0]],minimum=4,affine_only=True)
  for chart in report['charts']:
   stats['charts']+=1;stats['cliques']+=chart['nodes'][-1];stats['capped']+=len(chart['unsearched_large'])
   for sol in chart['found']:models.setdefault(tuple(sol['coeffs']),set()).update(sol['x'])
 result={'archive':path.name,'compressed_bytes':len(bts),'compressed_sha256':hashlib.sha256(bts).hexdigest(),'expanded_sha256':hashlib.sha256(raw).hexdigest(),'radius':radius,'orbit_bitcap':bitcap,'stats':dict(stats),'models':[{'coeffs':abc,'x':sorted(xs)} for abc,xs in models.items()],'seconds':time.monotonic()-t}
 path.with_name(path.name.split('.')[0]+f'-r{radius}.json').write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)
if __name__=='__main__':
 for s in sys.argv[3:]:run(Path(s),int(sys.argv[1]),int(sys.argv[2]))
