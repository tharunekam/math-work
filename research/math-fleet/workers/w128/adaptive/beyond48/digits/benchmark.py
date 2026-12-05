"""Compare identical concrete packing leaves using direct and precomputed digit encodings."""
from pathlib import Path
import argparse,gzip,json,os,re,subprocess,sys,time,zipfile
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent.parent))
from bench import prepare
BASE=1<<32;ROWS=prepare(45,'verified32')
def get_case(n):
 with zipfile.ZipFile(D.parent/'classification46.zip') as z:return json.loads(gzip.decompress(z.read(f'cube-{n:02d}.json.gz')))
def leafs(node,yes,no):
 if node[0]=='s':
  _,i,a,b=node;yield from leafs(a,[i,*yes],no);yield from leafs(b,yes,[i,*no]);return
 if node[0]=='e':return
 d,p=(0,[(node[1],1)]) if node[0]=='c' else node[1:]
 yield yes,no,d,p
def emit(n,limit):
 z=get_case(n);ys=[i for i,v in reversed(z['fixed']) if v];ns=[i for i,v in reversed(z['fixed']) if not v]
 leaves=list(leafs(z['tree'],ys,ns))[:limit];unique=sorted({i for y,n,d,p in leaves for i,c in p})
 def wrap(imps,body):return '\n'.join(['\n'.join('import '+i for i in imps),'namespace FourTermInterval.AffineCover.DigitCover.Benchmark','set_option maxRecDepth 100000','set_option maxHeartbeats 0',*body,'end FourTermInterval.AffineCover.DigitCover.Benchmark',''])
 codes={};atoms=[]
 for i in unique:
  m,w,q,a,d=ROWS[i];code=sum(BASE**x for x in range(a,a+w*d,d));codes[i]=code
  atoms.append(f'def r{i} : Row 45 bankWith32 := ⟨⟨{a},{d},{w},{w-q},1⟩,0x{code:x},by decide +kernel,by decide +kernel⟩')
 (D/'DigitAtoms.lean').write_text(wrap(['DigitCover'],atoms))
 packed=[];direct=[]
 for j,(yes,no,d,p) in enumerate(leaves):
  code=sum(c*codes[i] for i,c in p);weight=sum(c for _,c in p);assert weight<BASE
  rexp=[];pakes=[]
  for i,c in p:
   _,w,q,a,step=ROWS[i];rexp.append(f'⟨{a},{step},{w},{w-q},{c}⟩');pakes.append(f'(r{i},{c})')
  st=f'theorem checked{i}_{j} : ConditionalBranch bankWith32 45 23 {yes} {no} :=\n  '
  packed.append(st+f'checked (d := {d}) (z := 0x{code:x}) [{", ".join(pakes)}] (by decide +kernel)')
  direct.append(st+f'branch_leaf (.dual {d} [{", ".join(rexp)}]) (by decide +kernel)')
 (D/'DigitLeaves.lean').write_text(wrap(['DigitAtoms'],packed));(D/'DirectLeaves.lean').write_text(wrap(['ShardedCover'],direct))
 return {'leaves':len(leaves),'unique_rows':len(unique),'weighted_occurrences':sum(len(a[3]) for a in leaves)}
def run(names,result):
 root=D.parents[3];lean=root/'checker-env/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
 env=os.environ|{'LEAN_PATH':':'.join(str(p) for p in [D,D.parent,D.parent.parent,root/'ap-work/cert',root/'ap-work/window/check',root/'ap-work'])}
 for name in names:
  start=time.monotonic();log=D/(name+'.log');out=D/(name+'.olean')
  with log.open('w') as f:
   process=subprocess.run([str(lean),'-j1','-o',str(out),name+'.lean'],cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=200)
  assert process.returncode==0 and out.is_file() and out.stat().st_size>0,(name,log.read_text()[-1600:])
  result[name]={'seconds':round(time.monotonic()-start,3),'olean_bytes':out.stat().st_size};print(name,result[name],flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--leaves',type=int,default=12);p.add_argument('--case',type=int,default=46);a=p.parse_args()
 r=emit(a.case,a.leaves);print(r,flush=True)
 run(['DigitAtoms','DigitLeaves','DirectLeaves'],r);(D/'benchmark.json').write_text(json.dumps(r,indent=2)+'\n')
