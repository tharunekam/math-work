"""Check every adjacency and common-neighbor count of the marked projective completion."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

def projective_graph(p, k):
    count=p*p+p+1
    rows=[set() for _ in range(count)]
    infinity=count-1
    inverse4=pow(4,-1,p)
    def mark(j):return ((2*j*j-1)*inverse4)%p
    def endpoint(j,x):return j*p+x
    def fiber(i):return p*p+i
    def insert(a,b):
        assert a!=b and b not in rows[a] and a not in rows[b]
        rows[a].add(b);rows[b].add(a)
    def remove(a,b):
        assert b in rows[a] and a in rows[b]
        rows[a].remove(b);rows[b].remove(a)
    for i,j in combinations(range(p),2):
        if min(j-i,p+i-j)<=k//2:
            for x in range(p):insert(endpoint(i,x),endpoint(j,(i*j-x)%p))
    for i in range(p):
        j=(i+1)%p
        chosen=[((2*j*j-1-2*(a if 2*a+1<k else p-k+a))*inverse4)%p for a in range(k)]
        assert len(set(chosen))==k and chosen[0]==mark(j)
        for a,b in enumerate(chosen):
            partner=chosen[k-a-1]
            assert partner!=b and (b+partner-j*j)%p==0
            x=(i*j-b)%p
            remove(endpoint(i,x),endpoint(j,b));insert(endpoint(i,x),fiber(i))
            if a<k-a-1:insert(endpoint(j,b),endpoint(j,partner))
    for i in range(k):
        remove(fiber(i),endpoint(i,mark(i)));insert(infinity,fiber(i))
    for i in range(0,k,2):
        assert (mark(i)+mark(i+1)-i*(i+1))%p==0
        insert(endpoint(i,mark(i)),endpoint(i+1,mark(i+1)))
    for i,row in enumerate(rows):
        assert len(row)==k and i not in row and all(i in rows[y] for y in row)
    seen=set()
    for row in rows:
        for x,y in combinations(sorted(row),2):
            pair=x*count+y;assert pair not in seen;seen.add(pair)
    assert len(seen)==count*k*(k-1)//2
    return rows

if __name__=='__main__':
    primes=[3,5,7,11,13,17,19,23,29,31]
    family=sha256();total=0;orders=[]
    for p in primes:
        n=p*p+p+1
        for k in range(2,p,2):
            rows=projective_graph(p,k)
            family.update(json.dumps([p,k,[sorted(row) for row in rows]],separators=(',',':')).encode())
            total+=1
        orders.append(n)
    record={'odd_primes':primes,'orders':orders,'all_even_degrees':'2 through p−1','full_graphs':total,'checked':'All actual edges, vertex degrees, simple symmetric adjacency, and every pair of common neighbors','family_sha256':family.hexdigest()}
    Path(__file__).with_name('infinity-examples.json').write_text(json.dumps(record,indent=2,ensure_ascii=False)+'\n')
    print(record)
