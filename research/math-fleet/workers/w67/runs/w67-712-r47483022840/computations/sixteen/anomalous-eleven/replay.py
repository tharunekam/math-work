"""Verify the arbitrary-weight complete and one-anomalous blank-block cases."""
from collections import Counter
from fractions import Fraction
import hashlib,json
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import argparse,sys
def classification(rows,word):
    n=15
    arc=lambda i,j:rows[i]>>j&1
    blank=[sum(1<<j for j in range(n) if i==j or not (arc(i,j) or arc(j,i))) for i in range(n)]
    left=(1<<n)-1;g=[]
    while left:
        front=left&-left;q=0
        while front:
            bit=front&-front;i=bit.bit_length()-1;q|=bit;front=(front|blank[i])&~q
        left^=q;g.append(q)
    if len(g)!=3:return None
    holes=[(i,j) for i,j in combinations(range(n),2) if (arc(i,j) or arc(j,i)) and any(mask>>i&mask>>j&1 for mask in g)]
    if len(holes)>1:return None
    if holes:
        u,v=holes[0]
        if not arc(u,v):u,v=v,u
        C=next(q for q in g if q>>u&1)
        A,B=sorted([q for q in g if q!=C],key=int.bit_count)
    else:
        A,B,C=sorted(g);u=v=None
    g=[A,B,C];label=[next(k for k,q in enumerate(g) if q>>i&1)for i in range(n)]
    H={t for t,b in zip(combinations(range(n),3),word,strict=True) if b=='1'}
    if any(all(blank[i]>>j&1 for i,j in combinations(t,2)) for t in H):return None
    for i,j in combinations_with_replacement(range(n),2):
        assert arc(i,j)+arc(j,i)==(label[i]!=label[j])+(u is not None and {i,j}=={u,v})
    for t in combinations_with_replacement(range(n),3):
        i,j,k=t;mult=1 if i==k else 3 if i==j or j==k else 6
        exact=6*(t in H)+3*int(i==j!=k)*arc(i,k)+3*int(i!=j==k)*arc(j,i)
        calc=mult*int(not(label[i]==label[j]==label[k]))
        for c in set(t):
            ts=list(t);ts.remove(c);b1,b2=ts;calc-=3*(1+(b1!=b2))*arc(c,b1)*arc(c,b2)
        if u is not None and u in t and v in t:
            ts=list(t);ts.remove(u);ts.remove(v);z=ts[0]
            calc+=3*(2*(label[z]==2)-(z==u)-(z==v))
        assert exact==calc,(t,exact,calc)
    def order(mask):
        result=[]
        while mask:
            i=next((i for i in range(n) if mask>>i&1 and not rows[i]&mask),None)
            if i is None:return None
            result.append(i);mask^=1<<i
        assert len(result)<=11
        return result
    orders=[order(A|B),order(A|C),order(B|C)]
    assert orders[0] and any(orders[1:])
    if u is None:assert all(orders)
    return {'blocks':g,'inner_arc':None if u is None else [u,v],'orders':orders}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('rosters',type=Path);ap.add_argument('orders',type=Path);args=ap.parse_args()
    chain=[Fraction(k,100000)for k in [10000000,96150,60746,50615,45898,43186,41429,40200,39293,38596,38044,37597]]
    assert all(27*a*(1-b)**2>=4 for a,b in zip(chain,chain[1:])) and chain[-1]>Fraction(3,8)
    all_data={};counts={}
    for e,h in [(273,27),(274,30),(275,30)]:
        words=(args.rosters/f'{e}-h{h}.parents').read_text().splitlines()
        summary=Counter();records=[]
        for i,line in enumerate((args.rosters/f'e{e}-h{h}.rows.tsv').read_text().splitlines()):
            ix,*rows=map(int,line.split());cert=classification(rows,words[ix])
            if not cert:summary['other']+=1;continue
            status='complete' if cert['inner_arc'] is None else 'both' if all(cert['orders']) else 'one'
            summary[status]+=1;records.append(dict(index=i,ordinary=ix,**cert))
        counts[e]=dict(sorted(summary.items()));all_data[e]=records
    args.orders.write_text(json.dumps(all_data,separators=(',',':'))+'\n')
    total=sum(len(v)for v in all_data.values())
    print(json.dumps(dict(coeff_n11=str(chain[-1]),classes=counts,pair_coefficients=120*total,
        cubic_coefficients=680*total,orders_sha256=hashlib.sha256(args.orders.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':main()
