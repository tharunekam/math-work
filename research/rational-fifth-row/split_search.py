"""Search compatible root signs for all pairs of columns in the published grids."""
import argparse
import hashlib
import itertools
import json
import math
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

from prime_power_search import divisors, factor, square


def plan(rows):
    tasks = []
    for table, (a, b, _) in enumerate(rows, 1):
        assert len(a)==4 and len(b)==6 and a[0]==b[0]
        assert a==sorted(set(a)) and b==sorted(set(b))
        assert all(square(r*r+c*c-b[0]**2) for r in a for c in b)
        facts = {}
        for i, j in itertools.combinations(range(6),2):
            facts[i,j] = facts[j,i] = factor(b[j]-b[i]) + factor(b[j]+b[i])
        for i,j in itertools.combinations(range(6),2):
            options = []
            for k in range(6):
                if k in (i,j):
                    continue
                f,g = facts[k,i],facts[k,j]
                weights = math.prod(y+1 for y in (f+g).values())
                options.append((weights,k))
            for weights,k in sorted(options)[:2]:
                d1,d2 = b[i]**2-b[k]**2, b[j]**2-b[k]**2
                assert abs(d1)+abs(d2)<2**126
                tasks.append((table,i,j,k,d1,d2,facts[k,i],facts[k,j],weights))
    return tasks


def verify_control(b, i, j, k, d1, d2, f, top):
    """Direct fixed-denominator factorization, including both orders of the root sizes."""
    found=set()
    for q in range(1,top+1):
        q2=q*q
        mag=abs(d1)*q2
        sign_mod = q2 if q%2 else q2//2
        for lo in divisors(f+factor(q)+factor(q)):
            if lo**2>mag:
                break
            hi=mag//lo
            if (hi-lo)%2:
                continue
            small,large=(hi-lo)//2,(hi+lo)//2
            u,vi=(small,large) if d1>0 else (large,small)
            if math.gcd(u,q)!=1:
                continue
            vj2=u*u+d2*q2
            if not square(vj2):
                continue
            vj=math.isqrt(vj2)
            if (vi-vj)%sign_mod==0 or (vi+vj)%sign_mod==0:
                found.add((u,q))
    return found


def reconstruct(e, h, s, v, task, b, seen):
    _,i,j,k,d1,d2,f1,f2,_=task
    common=math.gcd(d1//e,d2//h)
    allowed={}
    for p in f1.keys() & f2.keys():
        count=0
        while common%p==0:
            count+=1
            common//=p
        if count:
            allowed[p]=count
    assert common==1
    for t in divisors(allowed):
        reduction=math.gcd(s,t)
        p=s//reduction
        r=v*(t//reduction)
        gap=abs(p*p*(t*e)-r*r*(d1//(t*e)))
        pr=p*r
        choices=[(gap,2*pr)]
        if pr%2 and gap%2==0:
            choices.append((gap//2,pr))
        for u,q in choices:
            if math.gcd(u,q)!=1:
                continue
            q2=q*q
            vi2,vj2=u*u+d1*q2,u*u+d2*q2
            assert square(vi2) and square(vj2)
            vi,vj=math.isqrt(vi2),math.isqrt(vj2)
            modulus=q2 if q%2 else q2//2
            assert (vi-vj)%modulus==0 or (vi+vj)%modulus==0
            seen.add((u,q))


def run(rows, tasks, engine, top):
    lines=[str(len(tasks))]
    for _,i,j,k,d1,d2,f,g,_ in tasks:
        keys=sorted(f.keys()|g.keys(), key=lambda p: (f[p]+g[p],p))
        lines.append(f'{1 if d1>0 else -1} {1 if d2>0 else -1} {len(keys)}')
        lines.extend(f'{p} {f[p]} {g[p]}' for p in keys)
    points=[set() for _ in rows]
    count_control=0
    data_hash=hashlib.sha256()
    with tempfile.TemporaryFile(mode='w+t') as inp:
        inp.write('\n'.join(lines)+'\n')
        inp.seek(0)
        proc=subprocess.Popen([engine],stdin=inp,stdout=subprocess.PIPE)
        current=-1
        seen=set()
        def finish_task():
            nonlocal count_control
            table,i,j,k,d1,d2,f,_,_=tasks[current]
            a,b,_=rows[table-1]
            control=verify_control(b,i,j,k,d1,d2,f,top)
            assert control=={(u,q) for u,q in seen if q<=top}, (table,i,j,k)
            count_control+=len(control)
            for u,q in seen:
                points[table-1].add(Fraction(u*u,q*q)-b[k]**2)
        for raw in proc.stdout:
            data_hash.update(raw)
            line=raw.decode('ascii').split()
            if line[0]=='task':
                if current>=0:
                    finish_task()
                current+=1
                assert int(line[1])==current
                seen=set()
            else:
                e,h,s,v=map(int,line)
                table=tasks[current][0]
                reconstruct(e,h,s,v,tasks[current],rows[table-1][1],seen)
        assert current==len(tasks)-1 and proc.wait()==0
        finish_task()
    counts=Counter()
    strong=[]
    witnesses=[]
    for table,((a,b,_),xs) in enumerate(zip(rows,points,strict=True),1):
        old={r*r-b[0]**2 for r in a}
        assert old<=xs
        for x in sorted(xs):
            hits=[j for j,c in enumerate(b) if square(x.numerator+c*c*x.denominator)]
            assert len(hits)>=3
            if x in old:
                assert len(hits)==6
                counts['known']+=1
                continue
            counts['extra_'+str(len(hits))]+=1
            if len(hits)>=4:
                strong.append([table,x.numerator,x.denominator,hits])
            if len(hits)>=5:
                q2=x.denominator
                rr=sorted([r*q2 for r in old]+[x.numerator])
                cc=sorted([b[j]**2*q2 for j in hits[:5]])
                rr,cc=[r-rr[0] for r in rr],[c+rr[0] for c in cc]
                assert len(set(rr))==len(set(cc))==5 and min(rr+cc)>=0
                roots=[[math.isqrt(r+c) for c in cc] for r in rr]
                assert all(roots[i][j]**2==rr[i]+cc[j] for i in range(5) for j in range(5))
                witness=dict(table=table,rows=rr,columns=cc,roots=roots)
                print(json.dumps(witness),flush=True)
                witnesses.append(witness)
    return dict(tables=len(rows),signed_triples=len(tasks),primitive_divisor_ratios=sum(t[-1] for t in tasks),
                engine_output_sha256=data_hash.hexdigest(),direct_control_max_denominator=top,
                direct_control_triple_points=count_control,coverage_counts=dict(sorted(counts.items())),
                additional_four_or_more=strong,witnesses=witnesses)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--engine',type=Path,required=True)
    cli.add_argument('--seeds',type=Path,default=Path(__file__).with_name('seeds.json'))
    cli.add_argument('--control',type=int,default=40)
    cli.add_argument('--output',type=Path,required=True)
    opt=cli.parse_args()
    assert opt.control>=1
    rows=json.loads(opt.seeds.read_text())
    data=run(rows,plan(rows),opt.engine.resolve(),opt.control)
    data['seeds_sha256']=hashlib.sha256(opt.seeds.read_bytes()).hexdigest()
    opt.output.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='additional_four_or_more'},indent=2))


if __name__=='__main__':
    main()
