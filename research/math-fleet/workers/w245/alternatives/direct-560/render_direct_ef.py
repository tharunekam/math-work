"""Render a direct H2 proof with legal numeric tables and deterministic positive-RUP hints."""
from measure_proof_layers import *
import argparse

POOL = """private def readPoolBits (w : Nat) : Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | f+1, h, l, q, acc =>
    if h = 0 then acc
    else if h % 2 = 1 then
      readPoolBits w f (h >>> 1) (l >>> w) q (((q <<< w)+(l % (1 <<< w))) :: acc)
    else readPoolBits w f (h >>> 1) l (q+1) acc

private def getPool (i : Nat) : List Nat :=
  let code := antecedentsRead i
  let w := code % 16
  let n := (code >>> 4) % 1024
  let v := code >>> 14
  readPoolBits w @FUEL@ (v >>> (n*w)) (v % (1 <<< (n*w))) 0 []

private def prepareRefs (o l : Nat → Clause) (base ci : Nat) : List Nat → List (Nat × Clause)
  | [] => []
  | j::js =>
    if j < base+ci then (j,if j < base then o j else l (j-base)) :: prepareRefs o l base ci js
    else prepareRefs o l base ci js

private def scanRefs (s : Clause) (hs : List Nat) (wait : List (Nat × Clause)) :
    List (Nat × Clause) → Clause × List Nat × List (Nat × Clause) × Bool
  | [] => (s,hs,wait,false)
  | (j,c)::rs =>
    if c.1 &&& s.1 ≠ 0 ∨ c.2 &&& s.2 ≠ 0 then scanRefs s hs wait rs
    else
      let p := c.1-(c.1 &&& s.2)
      let n := c.2-(c.2 &&& s.1)
      if p=0 ∧ n=0 then (s,j::hs,wait,true)
      else if n=0 ∧ p &&& (p-1)=0 then scanRefs (s.1 ||| p,s.2) (j::hs) wait rs
      else if p=0 ∧ n &&& (n-1)=0 then scanRefs (s.1,s.2 ||| n) (j::hs) wait rs
      else scanRefs s hs ((j,c)::wait) rs

private def recoverRefs : Nat → Clause → List Nat → List (Nat × Clause) → Nat
  | 0, _, _, _ => 0
  | f+1, s, hs, rows =>
    let r := scanRefs s hs [] rows
    if r.2.2.2 then r.2.1.foldl (fun w j => (w <<< 14)+(j+1)) 0
    else if r.1=s then 0 else recoverRefs f r.1 r.2.1 r.2.2.1

private def reconstruct (o l : Nat → Clause) (base ci : Nat) : Nat :=
  let c := l ci
  recoverRefs @SWEEPS@ (c.2,c.1) [] (prepareRefs o l base ci (getPool (ci / @GROUP@)))
"""

def recover(group,labels,ls,hs,orig):
    def masks(vs):
        p=n=0
        for v in vs:
            if v%2:p|=1<<(v//2)
            else:n|=1<<(v//2)
        return p,n
    allc=[masks([2*(abs(v)-1)+int(v>0) for v in r['lits']]) for r in orig]+[masks(vs) for vs in ls]
    base=len(orig); total=0; checks=0; maximum=0; longest=0; pools=[]
    digest=hashlib.sha256(); ids=[r['id'] for r in orig]
    actual_ids=[]
    for raw in gzip.open(here/'w116-direct-best.lrat.gz','rt'): actual_ids.append(int(raw.split()[0]))
    ids+=actual_ids
    assert len(ids)==len(allc)
    for off in range(0,len(ls),group):
        pool=sorted({p for row in hs[off:off+group] for p in row});pools.append(pool)
        for k in range(off,min(off+group,len(ls))):
            goal=base+k
            neg,pos=allc[goal]; work=[j for j in reversed(pool) if j<goal]; used=[]
            for sweep in range(1,561+1):
                before=len(used);pending=[];done=False
                for j in work:
                    p,n=allc[j];checks+=1
                    if p&pos or n&neg:continue
                    p-=p&neg;n-=n&pos
                    if p==n==0:used.append(j);done=True;break
                    if n==0 and not (p&(p-1)):pos|=p;used.append(j)
                    elif p==0 and not(n&(n-1)):neg|=n;used.append(j)
                    else:pending.append(j)
                if done:break
                if len(used)==before:raise ValueError(('RUP reconstruction stalled',k,sweep))
                work=pending[::-1]
            else:raise ValueError('sweep bound')
            longest=max(longest,sweep);maximum=max(maximum,len(used));total+=len(used)
            want=[(v//2+1)*(1 if v%2 else -1) for v in ls[k]]
            line=' '.join(map(str,[ids[goal],*want,0,*(ids[j] for j in used),0]))+'\n'
            digest.update(line.encode())
    return pools,dict(pass_bound=longest,maximum_reconstructed_hints=maximum,reconstructed_hints=total,
                     candidate_checks=checks,reconstructed_lrat_sha256=digest.hexdigest())
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--group',type=int,default=16)
    ap.add_argument('--output',type=Path);ap.add_argument('--receipt',type=Path);args=ap.parse_args()
    case,tp,mem,labels,ls,hs,orig=make()
    pools,stat=recover(args.group,labels,ls,hs,orig)
    assert all(len(p)<1024 for p in pools)
    words=[ef(p) for p in pools];assert all(readEF(w)==p for w,p in zip(words,pools))
    fuel=max(((w>>14) >> (((w>>4)%1024)*(w%16))).bit_length() for w in words)
    table='\n'.join(encoding.table('antecedents',words,32))+'\n'
    pool=table+POOL.replace('@FUEL@',str(fuel)).replace('@GROUP@',str(args.group)).replace('@SWEEPS@',str(stat['pass_bound']))
    _,lengths,splits,_=encoding.paths(ls)
    leaf=max(lengths)+1;depth=1+max(l for freq in splits.values() for l,_ in encoding.book(freq).values())
    template=(root/'render1040/w140/alternatives/rule-pool-8/reproduce/Replay.lean.in').read_text()
    literal=template[template.index('def literalSplit'):template.index('def litList')]
    literal=literal.replace('readLiterals 17 0 0',f'readLiterals {leaf} 0 0').replace('(literalDivides.getD m 0) 9 0 x',f'(literalDivides.getD m 0) {depth} 0 x')
    literal='\n'.join(build.numeric_literals(ls))+'\n'+literal
    origtable=gen.ttree('originalTable',labels)
    old=gen.ttree
    gen.ttree=lambda name,values: origtable if name=='originalTable' else (literal,0) if name=='learnedTable' else (pool,0)
    try:main=gen.make_data(mem,case)
    finally:gen.ttree=old
    import re
    main,count=re.subn(r'private def learned \(i : Nat\) := decodeLearn .*?\nprivate def hints := hintTable.get 0',
       'private def learned (i : Nat) : Clause := (learnedList i).foldl (fun c a =>\n  if a%2=1 then (c.1 ||| pt (a/2),c.2) else (c.1,c.2 ||| pt (a/2))) (0,0)\nprivate def hints := reconstruct original learned '+str(len(orig)),main)
    assert count==1
    oldfuel=max(map(len,hs));newfuel=stat['maximum_reconstructed_hints']
    main=main.replace(f'checkRows original learned hints {len(orig)} {oldfuel}',f'checkRows original learned hints {len(orig)} {newfuel}')
    main=main.replace(f'original learned hints {len(orig)} {oldfuel} hinit',f'original learned hints {len(orig)} {newfuel} hinit')
    main=serial_rows(main)
    source=gen.preamble(tp,case)+main+gen.endmatter(tp,case)
    credit='/- The colex geometry and RUP checker follow W116 and the canonical PR 177692. The learned literal tables use W140\x27s coding. W245 supplies this H2 trace and the ordered-hint reconstruction. -/\n'
    source=credit+source
    stat.update(group=args.group,learned_rows=len(ls),geometry_rows=len(labels),original_lrat_hints=sum(map(len,hs)),source_bytes=len(source.encode()),source_sha256=hashlib.sha256(source.encode()).hexdigest(),maximum_pool=max(map(len,pools)))
    print(json.dumps(stat),flush=True)
    if args.output:args.output.write_text(source)
    if args.receipt:args.receipt.write_text(json.dumps(stat,indent=2)+'\n')
if __name__=='__main__':main()
