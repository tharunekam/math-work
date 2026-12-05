"""Decode advice from the actual Lean source and verify its generated LRAT with lrat-check."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import multiprocessing as mp
import subprocess
import sys
from time import monotonic
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lean'))
from assemble import read_certificate
from geometric_cnf import instance
from propagation import prepare


def generate(j):
    bits=(packed[(j-first)//64]>>(((j-first)%64)*width))&((1<<width)-1)
    allowed=patterns[0]*(bits&filter_mask); priority=(bits>>filter_width)
    live=((1<<j)-1)&allowed
    falsified=0
    counts=initial[:]
    def mark(l):
        nonlocal live,falsified
        if (falsified>>l)&1:return
        falsified|=1<<l
        live &= ~occurrence[l^1]
        subtract=live & occurrence[l]
        for k,p in enumerate(counts):
            counts[k]=p^subtract
            subtract &= ~p
    for lit in rows[j]:mark(lit)
    chain=[]
    while len(chain)<=len(occurrence):
        candidates=live
        for p in counts[1:]:candidates &= ~p
        conflicts=candidates & ~counts[0]
        if conflicts:
            chain.append(conflicts.bit_length()-1);break
        if not candidates:raise RuntimeError(f'missing conflict {j}')
        preferred=candidates & (patterns[1]<<(priority-1)) if priority else 0
        k=(preferred or candidates).bit_length()-1
        lits=[l for l in rows[k] if not (falsified>>l)&1]
        if len(lits)!=1:raise RuntimeError((j,k,lits))
        chain.append(k);mark(lits[0]^1)
    else:raise RuntimeError(f'bound {j}')
    return len(chain), ' '.join(map(str,[num[j],*formal_rows[j],0,*(num[k] for k in chain),0]))+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('lean',type=Path);p.add_argument('certificate',type=Path)
    p.add_argument('original_cnf',type=Path);p.add_argument('checker',type=Path);p.add_argument('directory',type=Path)
    p.add_argument('--jobs',type=int,default=4);args=p.parse_args()
    t=monotonic();src=args.lean.read_text();packed=list(map(lambda x:int(x,0),re.search(r'^def rowAdvice : Array Nat := #\[(.+)\]$',src,re.M).group(1).split(',')))
    width=int(re.search(r'>>> \(\(j % 64\) \* (\d+)\)',src).group(1))
    mask_match=re.search(r'def permitted .*?\(a &&& (\d+)\) \* (0x[0-9a-f]+)',src)
    filter_mask=int(mask_match.group(1));filter_width=filter_mask.bit_length()
    if filter_mask!=(1<<filter_width)-1:raise ValueError('invalid packed mask')
    patterns=[int(mask_match.group(2),16)]
    pp=re.search(r'if classIndex = 0 then 0 else (0x[0-9a-f]+)',src);patterns.append(int(pp.group(1),16) if pp else 0)
    physical,rows,hints=read_certificate(args.certificate);first=len(rows)-len(hints)
    # The source's numeral tables, including the variable map, must equal the independently decoded LRAT.
    coeff={name:[int(x,0) for x in val.split(',')] for name,val in re.findall(r'^def (lit[A-B0-9]+|physical) : Array Nat := #\[(.*)\]$',src,re.M)}
    if physical!=coeff['physical']:raise RuntimeError('wrong variable map')
    compressed=[v for j in range((len(rows)+127)//128) for v in coeff['lit'+str(j)]]
    if len(compressed)!=len(rows):raise RuntimeError('wrong packed row count')
    for j,word in enumerate(compressed):
        r=[]
        while word>1:
            if word%2==0:r.append((coeff['litA'][j//256]>>(11*((word>>1)%32)))%2048);word>>=6
            elif word%4==1:r.append((coeff['litB'][j//256]>>(11*((word>>2)%64)))%2048);word>>=8
            else:r.append((word>>2)%2048);word>>=13
        if word!=1 or rows[j]!=r:raise RuntimeError(('wrong clause',j))
    variables,geometry=instance()
    varmap={(4096 if kind=='auxiliary' else 0)+256*a+16*b+c:i for i,(kind,a,b,c) in enumerate(variables,1)}
    dimacs_geometry={tuple(r):i for i,(_,r) in enumerate(geometry,1)}
    formal_rows=[[varmap[physical[v//2]]*(1 if v%2 else -1) for v in row] for row in rows]
    num=[dimacs_geometry[tuple(row)] for row in formal_rows[:first]]+list(range(len(geometry)+1,len(geometry)+1+len(hints)))
    occurrence,initial=prepare(rows,2*len(physical));args.directory.mkdir(exist_ok=True,parents=True)
    steps=0;most=0;digest=sha256()
    command=[str(args.checker),str(args.original_cnf)]
    result=subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    with mp.get_context('fork').Pool(args.jobs) as pool:
        for size,line in pool.imap(generate,range(first,len(rows)),chunksize=12):
            output=line.encode()
            result.stdin.write(output);digest.update(output);steps+=size;most=max(most,size)
    result.stdin.close()
    log=result.stdout.read().decode()
    result.wait()
    replayed=monotonic()
    if result.returncode or 'c VERIFIED' not in log:raise ValueError(result)
    data={'sha256':sha256(src.encode()).hexdigest(),'bytes':len(src.encode()),'geometric_inputs':first,'learned_steps':len(hints),'propagation_clauses':steps,'max_chain':most,'width':width,'regenerated_lrat_sha256':digest.hexdigest(),'replay_seconds':round(replayed-t,3),'python_workers':args.jobs,'lrat_check_command':command,'lrat_check_stdout':log,'lrat_check_exit':result.returncode,'lean_verified':False}
    (args.directory/'receipt.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,sort_keys=True),flush=True)
