"""Exact pair-cover search for a two-section partial direction design."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import json, sys, time
from build import read_blocks,write_rows
from neighborhood import residual
from patterns import kind,limits,per_point

def run(path,node_budget):
    fixed=read_blocks(path)
    sec=[b for b in fixed if max(kind(b))==3]
    cap=per_point(sec,limits(sec))
    for b in fixed:
        if b not in sec:
            for p in b:cap[p][kind(b)]-=1
    assert min(v for table in cap.values() for v in table.values())>=0
    rows=[r for r in residual(fixed) if all(cap[p].get(kind(r),0)>0 for p in r)]
    indices={e:i for i,e in enumerate(combinations(range(1,67),2))}
    pairs=[e for e in indices if all(not set(e)<=set(b) for b in fixed)]
    remaining=sum(1<<indices[e] for e in pairs)
    by_pair=[0]*2145;by_point={}
    labels={(1,0):0,(0,1):1,(1,1):2}
    quotas=[0]*201
    for p in cap:
        for k in cap[p]:quotas[3*p+labels[k]]=cap[p][k]
    requirements=[]
    for i,b in enumerate(rows):
        pm=0
        for e in combinations(b,2):
            j=indices[e];by_pair[j]|=1<<i;pm|=1<<j
        keys=[3*p+labels[kind(b)] for p in b]
        for key in keys:by_point[key]=by_point.get(key,0)|(1<<i)
        requirements.append((pm,keys))
    # Sort once by initial column size, so short remaining columns are tested first.
    initial=sorted([indices[e] for e in pairs],key=lambda j:by_pair[j].bit_count())
    maxnodes=0;maxdepth=0;first_pair=None;forced=0;dead=0;sol=None
    refutation={}
    inverse={j:e for e,j in indices.items()}
    def visit(edges,avail,stack):
        nonlocal maxnodes,maxdepth,first_pair,forced,dead,sol
        maxnodes+=1;maxdepth=max(maxdepth,len(stack))
        if edges==0:sol=stack[:];return True
        if maxnodes>=node_budget:raise TimeoutError
        degree=len(rows)+1;branch=0
        for j in initial:
            if not(edges>>j&1):continue
            opt=by_pair[j]&avail;n=opt.bit_count()
            if n==0:
                dead+=1
                refutation[tuple(stack)]=(inverse[j],[])
                return False
            if n<degree:degree=n;branch=opt;head=j
            if n==1:break
        if not stack:first_pair=next(e for e,j in indices.items() if j==head)
        if degree==1:forced+=1
        refutation[tuple(stack)]=(inverse[head],[])
        while branch:
            bit=branch&-branch;branch^=bit;i=bit.bit_length()-1
            refutation[tuple(stack)][1].append(i)
            pm,keys=requirements[i];denied=0
            for e in combinations(rows[i],2):denied|=by_pair[indices[e]]
            for key in keys:
                quotas[key]-=1
                if not quotas[key]:denied|=by_point[key]
            if visit(edges^pm,avail&~denied,[*stack,i]):return True
            for key in keys:quotas[key]+=1
        return False
    try:status='SAT' if visit(remaining,(1<<len(rows))-1,[]) else 'UNSAT'
    except TimeoutError:status='BUDGET'
    if status=='UNSAT':
        def proof(stack):
            e,ids=refutation[tuple(stack)]
            return {'uncovered_pair':e,'cases':[{'required_block':rows[i],'refutation':proof([*stack,i])} for i in ids]}
        path.with_suffix('.refutation.json').write_text(json.dumps(proof([]),indent=2)+'\n')
    if sol is not None:write_rows(path.with_suffix('.solved.txt'),fixed+[rows[i] for i in sol])
    return dict(source_sha256=sha256(path.read_bytes()).hexdigest(),input_rows=len(fixed),candidate_rows=len(rows),status=status,
                nodes=maxnodes,max_additional_depth=maxdepth,first_branch_pair=first_pair,unit_nodes=forced,zero_row_leaves=dead,node_limit=node_budget)

if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1]),int(sys.argv[2])),indent=2))
