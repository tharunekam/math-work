"""Verify the boundary independently with a union-mask dynamic program and a CRT decoder."""
import json
from pathlib import Path

def primes_through(n):
    return [x for x in range(2,n+1) if all(x%p for p in range(2,int(x**0.5)+1))]

def upper_verified(primes,width):
    expansions=0
    max_states=0
    for target in range(1,len(primes)+1):
        families=[]
        for p in primes:
            patterns=[]
            for residue in range(p):
                mask=sum(1<<slot for slot in range(residue,width,p))
                if mask.bit_count()<target:
                    patterns.append(mask)
            if patterns:
                families.append(patterns)
        if len(families)<target:
            continue
        states={0:0}
        for j,patterns in enumerate(families):
            remaining=len(families)-j-1
            nxt={}
            for used,score in states.items():
                expansions+=1
                if score+remaining>=target:
                    nxt[used]=max(nxt.get(used,-1),score)
                if score+1+remaining<target:
                    continue
                for pattern in patterns:
                    union=used|pattern
                    if union.bit_count()>=target:
                        continue
                    if score+1==target:
                        return False,expansions,max_states
                    nxt[union]=max(nxt.get(union,-1),score+1)
            states=nxt
            max_states=max(max_states,len(states))
            if not states:
                break
    return True,expansions,max_states

def decode(rows,width):
    z,period=0,1
    for entry in rows:
        p,r=entry['p'],entry['r']
        z+=period*(((-r-z)*pow(period,-1,p))%p)
        period*=p
    if z==0:
        z=period
    neighbors=sorted({x for x in range(width) if any((z+x)%row['p']==0 for row in rows)})
    if len(neighbors)>=len(rows):
        raise AssertionError((z,width,neighbors))
    for row in rows:
        p,r=row['p'],row['r']
        assert [x for x in range(width) if (z+x)%p==0]==list(range(r,width,p))
    return z,period,neighbors

def verify(source):
    table=json.loads(Path(source).read_text())
    output=[]
    for item in table:
        n,h0=item['n'],item['h']
        primes=primes_through(n)
        rows=item['lower']
        assert all(row['p'] in primes and 0<=row['r']<row['p'] for row in rows)
        assert len(set(row['p'] for row in rows))==len(rows)
        offset,period,neighbors=decode(rows,h0-1)
        ok,nodes,peak=upper_verified(primes,h0)
        assert ok
        output.append(dict(n=n,h=h0,bad_first_integer=offset,bad_slots=h0-1,
            crt_period=period,neighbors=neighbors,upper_expanded=nodes,upper_peak_masks=peak))
    return output

if __name__=='__main__':
    import sys
    print(json.dumps(verify(sys.argv[1]),indent=2))
