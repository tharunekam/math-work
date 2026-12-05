"""Recover a conventional positive LRAT solely from the compact Lean tables and verify it."""
import argparse
from collections import Counter
import gzip
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from render import HERE,ROOT,data,digest,TARGET,PINS
from compact import PORTABLE, fixed, decode, ar, table
from verify import rule_rows
from compact import decode_pools

def memfile(name, raw):
    fd=os.memfd_create(name)
    with os.fdopen(os.dup(fd),'wb') as f: f.write(raw)
    return fd,Path('/proc/self/fd')/str(fd)

def audit(path, trace):
    src=path.read_text()
    d=data(trace)
    b=len(d['ids'])
    n=len(d['literals'])
    result={}
    dimacs=('p cnf %d %d\n'%(len(d['variables']),len(d['rows']))+''.join(
        ' '.join(map(str,c))+' 0\n' for _,c in d['rows'])).encode()
    fd,cnf=memfile('w246-cnf',dimacs)
    frames=decode(src,b)
    assert frames==[i-1 for i in d['ids']]
    arrays={k:fixed(src,k,l,w) for k,l,w in [('binomials',119,14),('packedPair',120,8),
            ('pairStarts',120,16),('ruleUnits',8,13),('denseGroups',33,320),('physical',len(d['codes']),16)]}
    assert arrays['physical']==d['codes']
    blocks=[frames[i:i+32] for i in range(0,b,32)]
    old='\n'.join(ar(k,v) for k,v in arrays.items())+'\n'+'\n'.join(table('baseMask',
        [sum(1<<(x-g[0]) for x in g) for g in blocks],64))+'\n'+ar('baseOff',[g[0] for g in blocks])
    old+='\ndef originalSelector (i : Nat) := baseMaskRead (i / 32)\n'+src
    rows=rule_rows(old,n,b,cnf)
    assert len(rows)==n and rows[:b]==d['literals'][:b]
    assert all(sorted(l)==sorted(r) for l,r in zip(rows[b:],d['literals'][b:]))
    size=int(re.search(r'poolValues \(off / (\d+)\)',src)[1])
    assert f'let off := i - {b}' in src
    pools=decode_pools(src,n-b)
    masks=[sum(1<<v for v in set(row)) for row in rows]
    physical={256*a+16*bb+c+4096*(tag=='auxiliary'):i for i,(tag,a,bb,c) in enumerate(d['variables'],1)}
    original_vars=[physical[g] for g in arrays['physical']]
    proof=io.StringIO()
    def orig_id(i): return frames[i]+1 if i<b else len(d['rows'])+1+i-b
    scans=0; hints=0; stages=Counter()
    fast='def scanPlan : Array Nat' in src
    if fast:
        from inputs import array
        plans=array(src,'scanPlan')
        even=int(re.search(r'^def evenBits : Nat := (0x[0-9a-f]+)
        idx=b+off
        options=[h for h in pools[off//size] if h<idx]
        m=masks[idx];chain=[]
        if fast:
            mode=(plans[off//64] >> (2*(off%64))) & 3
            if mode & 1: options.reverse()
            true_mask=((m&even)<<1)|((m-(m&even))>>1)
            for sweep in range(1,81):
                before=m;remain=[]
                for j in options:
                    scans+=1; parent=masks[j]
                    if parent & true_mask:continue
                    left=parent-(parent&m)
                    if left==0:
                        chain.append(j);break
                    if left & (left-1):remain.append(j);continue
                    other=left>>1 if not (left&even) else left<<1
                    true_mask|=left;m|=other;chain.append(j)
                else:
                    assert before!=m, ('stalled',idx)
                    options=list(reversed(remain)) if mode>=2 else remain
                    continue
                break
            else: raise ValueError(('fast depth',idx))
        else:
            for sweep in range(1,81):
                prev=m
                for h in options:
                    scans+=1;unassigned=masks[h]&~m
                    if unassigned==0:
                        chain.append(h);break
                    if unassigned & (unassigned-1)==0:
                        bit=1<<((unassigned.bit_length()-1)^1)
                        if not (m & bit):m|=bit;chain.append(h)
                else:
                    assert m!=prev, ('stalled',idx)
                    continue
                break
            else:raise ValueError(('depth',idx))
        hints+=len(chain);stages[sweep]+=1
        clause=[(1 if l%2 else -1)*original_vars[l//2] for l in rows[idx]]
        print(orig_id(idx),*clause,0,*(orig_id(h) for h in chain),0,file=proof)
    result['recovered_lrat_sha256']=digest(proof.getvalue().encode())
    f2,tr=memfile('w246-source-recovered-lrat',proof.getvalue().encode())
    checker=ROOT/'geometry-h4/lrat-check'
    proc=subprocess.run([str(checker),str(cnf),str(tr)],capture_output=True,text=True,pass_fds=(fd,f2))
    os.close(fd);os.close(f2)
    assert proc.returncode==0 and 'c VERIFIED' in proc.stdout.splitlines()
    with TemporaryDirectory(dir=HERE) as td:
        w=Path(td)
        for sub in ['proofs','reductions','tools','data']:(w/sub).mkdir()
        (w/'tools/lint.py').symlink_to(ROOT/'upstream-official-lint.py')
        cf,cat=memfile('w246-official-catalog',gzip.decompress((ROOT/'w140-h4-r1-h1/opt/canonical-catalog.json.gz').read_bytes()))
        (w/'data/catalog.json').symlink_to(cat)
        (w/('reductions/'+TARGET.rsplit('.',1)[0]+'.lean')).symlink_to(HERE/'canonical-reduction.lean')
        rel='proofs/'+TARGET+'.lean';(w/rel).symlink_to(path.resolve())
        z=subprocess.run([sys.executable,'-I','tools/lint.py',rel,'data/catalog.json'],cwd=w,capture_output=True,text=True,pass_fds=(cf,))
        os.close(cf)
        if not z.stdout: raise ValueError(z.stderr)
    lint=json.loads(z.stdout)
    if len(src.encode())<=524288:assert z.returncode==0 and lint['ok'],lint
    return dict(target=TARGET,source_sha256=digest(src.encode()),source_bytes=len(src.encode()),cnf_sha256=digest(dimacs),
                stored_learned=n-b,geometric_inputs=b,all_original_geometric_clauses_matched=len(d['rows']),
                source_derived_RUP_hints=hints,total_scan_visits=scans,sweep_histogram=stages,
                checker_sha256=digest(checker.read_bytes()),checker_command='lrat-check exact.cnf recovered.lrat',
                checker_exit=proc.returncode,checker_stdout=proc.stdout,checker_stderr=proc.stderr,
                official_lint=lint,**result)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('trace',type=Path)
    a=p.parse_args()
    print(json.dumps(audit(a.source,a.trace),indent=2))
,src,re.M)[1],16)
        assert even==sum(1<<(2*i) for i in range(len(d['codes'])))
        assert len(plans)==(n-b+63)//64
    for off in range(n-b):
        idx=b+off
        options=[h for h in pools[off//size] if h<idx]
        m=masks[idx];chain=[]
        if fast:
            mode=(plans[off//64] >> (2*(off%64))) & 3
            if mode & 1: options.reverse()
            true_mask=((m&even)<<1)|((m-(m&even))>>1)
            for sweep in range(1,81):
                before=m;remain=[]
                for j in options:
                    scans+=1; parent=masks[j]
                    if parent & true_mask:continue
                    left=parent-(parent&m)
                    if left==0:
                        chain.append(j);break
                    if left & (left-1):remain.append(j);continue
                    other=left>>1 if not (left&even) else left<<1
                    true_mask|=left;m|=other;chain.append(j)
                else:
                    assert before!=m, ('stalled',idx)
                    options=list(reversed(remain)) if mode>=2 else remain
                    continue
                break
            else: raise ValueError(('fast depth',idx))
        else:
            for sweep in range(1,81):
                prev=m
                for h in options:
                    scans+=1;unassigned=masks[h]&~m
                    if unassigned==0:
                        chain.append(h);break
                    if unassigned & (unassigned-1)==0:
                        bit=1<<((unassigned.bit_length()-1)^1)
                        if not (m & bit):m|=bit;chain.append(h)
                else:
                    assert m!=prev, ('stalled',idx)
                    continue
                break
            else:raise ValueError(('depth',idx))
        hints+=len(chain);stages[sweep]+=1
        clause=[(1 if l%2 else -1)*original_vars[l//2] for l in rows[idx]]
        print(orig_id(idx),*clause,0,*(orig_id(h) for h in chain),0,file=proof)
    result['recovered_lrat_sha256']=digest(proof.getvalue().encode())
    f2,tr=memfile('w246-source-recovered-lrat',proof.getvalue().encode())
    checker=ROOT/'geometry-h4/lrat-check'
    proc=subprocess.run([str(checker),str(cnf),str(tr)],capture_output=True,text=True,pass_fds=(fd,f2))
    os.close(fd);os.close(f2)
    assert proc.returncode==0 and 'c VERIFIED' in proc.stdout.splitlines()
    with TemporaryDirectory(dir=HERE) as td:
        w=Path(td)
        for sub in ['proofs','reductions','tools','data']:(w/sub).mkdir()
        (w/'tools/lint.py').symlink_to(ROOT/'upstream-official-lint.py')
        cf,cat=memfile('w246-official-catalog',gzip.decompress((ROOT/'w140-h4-r1-h1/opt/canonical-catalog.json.gz').read_bytes()))
        (w/'data/catalog.json').symlink_to(cat)
        (w/('reductions/'+TARGET.rsplit('.',1)[0]+'.lean')).symlink_to(HERE/'canonical-reduction.lean')
        rel='proofs/'+TARGET+'.lean';(w/rel).symlink_to(path.resolve())
        z=subprocess.run([sys.executable,'-I','tools/lint.py',rel,'data/catalog.json'],cwd=w,capture_output=True,text=True,pass_fds=(cf,))
        os.close(cf)
        if not z.stdout: raise ValueError(z.stderr)
    lint=json.loads(z.stdout)
    if len(src.encode())<=524288:assert z.returncode==0 and lint['ok'],lint
    return dict(target=TARGET,source_sha256=digest(src.encode()),source_bytes=len(src.encode()),cnf_sha256=digest(dimacs),
                stored_learned=n-b,geometric_inputs=b,all_original_geometric_clauses_matched=len(d['rows']),
                source_derived_RUP_hints=hints,total_scan_visits=scans,sweep_histogram=stages,
                checker_sha256=digest(checker.read_bytes()),checker_command='lrat-check exact.cnf recovered.lrat',
                checker_exit=proc.returncode,checker_stdout=proc.stdout,checker_stderr=proc.stderr,
                official_lint=lint,**result)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('trace',type=Path)
    a=p.parse_args()
    print(json.dumps(audit(a.source,a.trace),indent=2))
