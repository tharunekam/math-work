"""Extract independently checkable pruning arithmetic from pinned H3 searches.

Generate one Lean row with --w BASE --lean OUTPUT. Generate all row witnesses
in deterministic gzip-compressed JSONL using --archive PATH. The compressed rows
retain the traversal ordinal and raw slab for joining to an independent tree.
"""
import argparse
import gzip
import hashlib
import json
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import prod
from pathlib import Path

SOURCE_SHA = "2110105f5bd663dea4e567cfc813dbc956aa6e840a3049e039239e72b6100fc3"
TARGET = F(4196191,4194304)

def subst(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old,new)

def load(source):
    global code
    assert hashlib.sha256(source.encode()).hexdigest() == SOURCE_SHA
    s=subst(source,'        tail-=F(4,3*Z)','        tail-=F(1365,1024*Z)')
    s=subst(s,'    @lru_cache(None)\n    def terminal_cap(L):',
              '    header(terminals,base,tail)\n    @lru_cache(None)\n    def terminal_cap(L):')
    s=subst(s,'        return prod((ceiling(max(L,2*q-1,floors[q])) for q in tags),start=F(1))',
              '        prices=tuple(max(L,2*q-1,floors[q]) for q in tags)\n'
              '        record_floors(L,tags,prices)\n'
              '        return prod(map(ceiling,prices),start=F(1))')
    s=subst(s,"        tally['visited']+=1","        rawL=L\n        tally['visited']+=1")
    s=subst(s,"            tally['lower']+=1;return",
              "            record_lower(tally['visited'],rawL,tags,ratio)\n            tally['lower']+=1;return")
    s=subst(s,'        if upper<TARGET:',"        record_upper(tally['visited'],rawL,L,tags,ratio,upper)\n        if upper<TARGET:")
    code=compile(s,'six_holes_traced.py','exec')

def frac(v):
    return [v.numerator,v.denominator]

def exponent(v):
    e=v.bit_length()-1
    assert 2**e==v
    return e

def extract(case):
    w,group,expected=case
    residue = group>0
    floors={}
    low=[]
    levels=defaultdict(lambda:defaultdict(list))
    prefix={}
    params={}
    def header(ts,base,tail):
        params.update(terminals=ts,baseTail=base/(1-tail))
    def record_floors(L,tags,f):
        floors[L,tags]=tuple(zip(tags,f))
    def record_lower(index,raw,tags,r):
        assert r>=TARGET
        low.append([index,exponent(raw),tags,*frac(r)])
    def record_upper(index,raw,L,tags,r,upper):
        assert r<TARGET
        fs=floors[L,tags]
        if L not in prefix:
            prefix[L]=params['baseTail']*prod((F(p+1,p-1) for p in params['terminals'] if p>=L),start=F(1))
        actual=r*prefix[L]*prod((F(f+1,f-1) for _,f in fs),start=F(1))
        assert upper==actual
        levels[L][fs].append([index,exponent(raw),*frac(r),int(upper<TARGET)])
    env={'__name__':'row','header':header,'record_floors':record_floors,'record_lower':record_lower,'record_upper':record_upper}
    exec(code,env)
    tally=env['run'](w,2**53,limit=40000,lookahead=6,residue_bound=residue)
    assert not tally['cutoff'] and not tally['visit limit']
    assert tuple(tally[k] for k in ('visited','upper','lower'))==expected
    data=[]
    ids=[v[0] for v in low]
    for L in sorted(levels):
        bs=[]
        for fs,rows in sorted(levels[L].items()):
            bs.append([fs,rows])
            ids.extend(r[0] for r in rows)
        data.append([exponent(L),frac(prefix[L]),bs])
    assert sorted(ids)==list(range(1,expected[0]+1))
    return {'w':w,'residue':residue,'Z_exp':53,'terminals':params['terminals'],
            'baseTail':frac(params['baseTail']),'low':low,'levels':data,
            'counts':[expected[2],expected[1],expected[0]-expected[2]-expected[1]]}

def lean_row(d):
    def lr(a): return '⟨'+str(a[0])+','+str(a[1])+'⟩'
    def seq(xs): return '['+','.join(xs)+']'
    def boolean(v): return 'true' if v else 'false'
    w=d['w']
    lines=['module','prelude','public import WitegPruneArithmetic','@[expose] public section',
           'namespace WitegPruneRow'+str(w),'noncomputable section','open WitegPruneArithmetic',
           'set_option maxRecDepth 16384','set_option maxHeartbeats 3000000',
           'def cfg : Header := ⟨%d,53,%s,%s,%s⟩'%(w,boolean(d['residue']),seq(map(str,d['terminals'])),lr(d['baseTail'])),
           'private theorem config_ok : checkHeader cfg = true := by decide +kernel',
           'def lows : List Ratio := '+seq(lr(r[-2:]) for r in d['low']),
           'private theorem lows_ok : lows.all checkLower = true := by decide +kernel']
    lvnames=[]
    proofs=[]
    for i,(e,price,groups) in enumerate(d['levels']):
        name='lv'+str(i)
        lvnames.append(name)
        proofs.append(name+'_ok')
        blocks=[]
        for fs,rows in groups:
            rates=seq('⟨%d,%s,%s⟩'%(raw,lr((n,den)),boolean(upper)) for _,raw,n,den,upper in rows)
            pairs=seq('(%d,%d)'%tuple(pair) for pair in fs)
            blocks.append('  ⟨'+pairs+','+rates+'⟩')
        lines.extend(['def '+name+' : Level := ⟨'+str(e)+','+lr(price)+',[',',\n'.join(blocks)+']⟩',
                      'private theorem '+name+'_ok : checkLevel cfg '+name+' = true := by decide +kernel'])
    counts='('+','.join(map(str,d['counts']))+')'
    lines+=['def levels : List Level := '+seq(lvnames),
            'theorem checked : checkHeader cfg = true ∧ lows.all checkLower = true ∧',
            '    levels.all (checkLevel cfg) = true ∧ checkedCounts lows levels = '+counts+' := by',
            '  refine ⟨config_ok,lows_ok,?_,?_⟩',
            '  · simp only [levels, List.all_cons, List.all_nil, '+', '.join(proofs)+', Bool.and_self]',
            '  · decide +kernel',
            '#print axioms checked','end','end WitegPruneRow'+str(w)]
    return '\n'.join(lines)+'\n'

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source',type=Path)
    cli.add_argument('receipt',type=Path)
    cli.add_argument('--w',type=int)
    cli.add_argument('--lean',type=Path)
    cli.add_argument('--archive',type=Path)
    cli.add_argument('--workers',type=int,default=1)
    args=cli.parse_args()
    if not (args.archive or (args.lean and args.w)): cli.error('choose an archive or a single Lean row')
    source=args.source.read_text()
    summary=json.loads(args.receipt.read_text())
    cases=[(r['w'],r['group'],(r['visited'],r['upper'],r['lower'])) for r in summary['rows'] if args.w in (None,r['w'])]
    assert len(cases)==(922 if args.w is None else 1)
    with ProcessPoolExecutor(max_workers=args.workers,initializer=load,initargs=(source,)) as pool:
        rows=pool.map(extract,cases,chunksize=2)
        if args.archive:
            with args.archive.open('wb') as f, gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=6) as out:
                for d in rows:
                    out.write(json.dumps(d,separators=(',',':')).encode()+b'\n')
        else:
            row=next(rows)
            args.lean.write_text(lean_row(row))
            print(row['w'],row['counts'],len(row['levels']),sum(len(g) for _,_,g in row['levels']),flush=True)

if __name__=='__main__':
    main()
