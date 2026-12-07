"""Compile exact Lean blocks concurrently, then derive a lower bound for any full witness."""
from pathlib import Path
import argparse,concurrent.futures,csv,os,subprocess,time
from block_primes import block_source

def compile_one(exe,root,name):
    source=root/(name+'.lean');out=root/(name+'.olean');log=root/(name+'.log')
    if out.exists() and out.stat().st_mtime>=source.stat().st_mtime:return
    start=time.monotonic()
    with log.open('w') as stream:
        run=subprocess.run([exe,'-o',out.name,source.name],cwd=root,stdout=stream,stderr=subprocess.STDOUT)
    if run.returncode:raise RuntimeError(f'{name} failed: '+log.read_text()[-1000:])
    print('checked',name,round(time.monotonic()-start,2),flush=True)

def save(path,s):
    if not path.exists() or path.read_text()!=s:path.write_text(s)

def aggregate(num):
    bound=96*num
    names=[f'Bound{96*b:07d}' for b in range(num)]
    s=[*(f'import {n}' for n in names),'','namespace Erdos203Work.SmallBound',
       'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
       f'private theorem verified_blocks (b : Fin {num}) (j : Fin 96)',
       '    (hm : (96*b.val+j.val).Coprime 6) :',
       '    ∃ k l : ℕ, (2^k*3^l*(96*b.val+j.val)+1).Prime := by','  fin_cases b']
    s += [f'  · exact block{96*b:07d} j hm' for b in range(num)]
    s += [f'theorem multiplier_gt_{bound} (m : ℕ) (hm : m.Coprime 6)',
          f'    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : {bound} < m := by',
          '  by_contra! low',f'  by_cases edge : m={bound}',
          f'  · subst m; exact (by decide : ¬ Nat.Coprime {bound} 6) hm',
          f'  let b : Fin {num} := ⟨m/96, by omega⟩','  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩',
          '  have eq : 96*b.val+j.val=m := by dsimp [b,j]; omega',
          '  obtain ⟨k,l,prime⟩ := verified_blocks b j (eq ▸ hm)',
          '  exact h k l (by simpa only [eq] using prime)','end Erdos203Work.SmallBound','']
    return '\n'.join(s)

def main():
    p=argparse.ArgumentParser();p.add_argument('trace',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--blocks',default=125,type=int);p.add_argument('--jobs',default=3,type=int);p.add_argument('--lean',default='lean')
    a=p.parse_args();root=a.output.resolve();root.mkdir(parents=True,exist_ok=True)
    os.environ['LEAN_PATH']=str(root)+':'+os.environ.get('LEAN_PATH','')
    table={int(m):tuple(map(int,(k,l,p,g))) for m,k,l,p,g in csv.reader(a.trace.open())}
    for b in range(a.blocks):save(root/f'Bound{96*b:07d}.lean',block_source(96*b,table))
    last=0
    stages=sorted({min(a.blocks,k) for k in [1,8,32,a.blocks]})
    for num in stages:
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            list(pool.map(lambda b:compile_one(a.lean,root,f'Bound{96*b:07d}'),range(last,num)))
        name=f'LowerBound{96*num}'
        save(root/(name+'.lean'),aggregate(num));compile_one(a.lean,root,name)
        last=num
if __name__=='__main__':main()
