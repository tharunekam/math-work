from collections import Counter
from functools import partial
from pathlib import Path
import argparse, csv, json, time

def bounds(n, bank):
    if bank in ('verified', 'verified32'):
        basic = [(4,3),(12,8),(18,11),(24,14),(30,18)]
        if bank=='verified32': basic.append((32,18))
        return {k:b for k,b in basic if k<n}
    if bank == 'literature':
        import re
        text=(Path(__file__).parents[1]/'lower/cariboni-witnesses.txt').read_text()
        pre={int(k):int(v) for k,v in re.findall(r'a\((\d+)\)=(\d+)',text)}
        pre.update({1:1,2:2,3:3,4:3})
    else:
        with open(Path(__file__).parents[1]/'search/fast-run.tsv') as f:
            pre={int(r['n']):int(r['upper']) for r in csv.DictReader(f,delimiter='\t')}
    return {k:b for k,b in pre.items() if 4<=k<n and (k==4 or b==pre[k-1])}

def prepare(n,bank):
    rows=[]
    for w,b in bounds(n,bank).items():
        for d in range(1,(n-1)//(w-1)+1):
            for a in range(n-(w-1)*d):
                mask=sum(1<<(a+d*j) for j in range(w))
                rows.append((mask,w,w-b,a,d))
    return rows

def solve(n,b,bank,limit,export):
    start=time.monotonic()
    rows=prepare(n,bank)
    stats=Counter()
    def visit(yes,no):
        stats['nodes']+=1
        if stats['nodes']>limit:raise TimeoutError
        need=n-b-no.bit_count()
        if need<=0:return ['p'] if export else 0
        work=[]
        unknown=((1<<n)-1)^yes^no
        forced_on=0
        forced_off=0
        for ix,(mask,w,holes,a,d) in enumerate(rows):
            x=mask&unknown
            v=holes-(mask&no).bit_count()
            size=x.bit_count()
            if v>size:
                stats['conflict']+=1
                return ['c',ix] if export else 0
            if v<1:continue
            if v>=need:
                stats['single']+=1
                return ['p',ix] if export else 0
            if size==v: forced_off|=x
            if v==need-1: forced_on |= unknown^x
            work.append((x,v,size,ix))
        # Only a split records forced signs. All terminal justifications are checked independently.
        for order in (lambda z:z[2]/z[1], lambda z:(-(z[1]/need if z[1]>1 else 0.01),z[2]/z[1])):
            work.sort(key=order)
            covered=0;benefit=0;proof=[]
            for x,v,size,ix in work:
                if not covered&x:
                    covered|=x;benefit+=v
                    if export:proof.append(ix)
                    if benefit>=need:
                        stats['packing']+=1
                        return ['p',*proof] if export else 0
            if benefit==need-1:forced_on|=unknown^covered
        weights=[0.]*n
        for x,v,size,ix in work:
            weight=(v/size)**4
            if size>5 and v<size:continue
            while x:
                bit=x&-x;x-=bit;weights[bit.bit_length()-1]+=weight
        choices=forced_on|forced_off or unknown
        pivot=max((i for i in range(n) if (choices>>i)&1),key=weights.__getitem__)
        bit=1<<pivot
        on=visit(yes|bit,no);off=visit(yes,no|bit)
        return ['s',pivot,on,off] if export else 0
    try:tree=visit(0,0);complete=True
    except TimeoutError:tree=None;complete=False
    result={'n':n,'upper':b,'bank':bank,'bounds':bounds(n,bank),'rows':len(rows),'complete':complete,'seconds':round(time.monotonic()-start,3),'stats':dict(stats)}
    if tree is not None and export:
        path=Path(__file__).parent/f'tree-{n}-{bank}.json'
        path.write_text(json.dumps({'result':result,'tree':tree},separators=(',',':')))
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('b',type=int)
    p.add_argument('--bank',default='verified');p.add_argument('--limit',type=int,default=30000)
    p.add_argument('--export',action='store_true');args=p.parse_args()
    print(json.dumps(solve(args.n,args.b,args.bank,args.limit,args.export)),flush=True)
