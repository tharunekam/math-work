"""Build 32-block groups, keeping each arithmetic case split short."""
import argparse,concurrent.futures,csv,os
from pathlib import Path
from block_primes import block_source
from compile_blocks import save,compile_one

def group_source(g):
    base=g*3072
    s=[*(f'import Bound{base+96*b:07d}' for b in range(32)),
       'namespace Erdos203Work.SmallBound','set_option maxHeartbeats 0',
       f'theorem group{g:04d} (b : Fin 32) (j : Fin 96) (hm : ({base}+96*b.val+j.val).Coprime 6) :',
       f'    ∃ k l : ℕ, (2^k*3^l*({base}+96*b.val+j.val)+1).Prime := by','  fin_cases b']
    s.extend(f'  · exact block{base+96*b:07d} j hm' for b in range(32))
    return '\n'.join(s+['end Erdos203Work.SmallBound',''])

def top(n):
    bound=3072*n
    s=[*(f'import BoundGroup{g:04d}' for g in range(n)),
       'namespace Erdos203Work.SmallBound','set_option maxHeartbeats 0','set_option maxRecDepth 32768',
       f'private theorem good (g : Fin {n}) (b : Fin 32) (j : Fin 96)',
       '    (h : (3072*g.val+96*b.val+j.val).Coprime 6) :',
       '    ∃ k l : ℕ, (2^k*3^l*(3072*g.val+96*b.val+j.val)+1).Prime := by',
       '  fin_cases g']
    s.extend(f'  · exact group{g:04d} b j h' for g in range(n))
    s+=[f'theorem multiplier_gt_{bound} (m : ℕ) (hm : m.Coprime 6)',
        f'    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : {bound} < m := by',
        '  by_contra! low',f'  by_cases edge : m={bound}',
        f'  · subst m; exact (by decide : ¬ Nat.Coprime {bound} 6) hm',
        f'  let g : Fin {n} := ⟨m/3072, by omega⟩',
        '  let b : Fin 32 := ⟨(m/96)%32,Nat.mod_lt _ (by decide)⟩',
        '  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩',
        '  have eq : 3072*g.val+96*b.val+j.val=m := by dsimp [g,b,j]; omega',
        '  obtain ⟨k,l,prime⟩ := good g b j (eq ▸ hm)',
        '  exact h k l (by simpa only [eq] using prime)','end Erdos203Work.SmallBound','']
    return '\n'.join(s)

def main():
    p=argparse.ArgumentParser();p.add_argument('trace',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--groups',type=int,default=33);p.add_argument('--jobs',type=int,default=3);p.add_argument('--lean',default='lean')
    a=p.parse_args();root=a.output.resolve();root.mkdir(parents=True,exist_ok=True)
    os.environ['LEAN_PATH']=str(root)+':'+os.environ.get('LEAN_PATH','')
    table={}
    with a.trace.open() as f:
        for m,k,l,p,g in csv.reader(f):
            m=int(m)
            if m>=3072*a.groups:break
            table[m]=tuple(map(int,(k,l,p,g)))
    for group in range(a.groups):
        names=[]
        for b in range(32):
            base=3072*group+96*b;name=f'Bound{base:07d}';names.append(name)
            save(root/(name+'.lean'),block_source(base,table))
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            list(pool.map(lambda n:compile_one(a.lean,root,n),names))
        name=f'BoundGroup{group:04d}';save(root/(name+'.lean'),group_source(group));compile_one(a.lean,root,name)
        if group+1 in {1,5,16,33,a.groups}:
            name=f'GroupedLower{3072*(group+1)}';save(root/(name+'.lean'),top(group+1));compile_one(a.lean,root,name)
if __name__=='__main__':main()
