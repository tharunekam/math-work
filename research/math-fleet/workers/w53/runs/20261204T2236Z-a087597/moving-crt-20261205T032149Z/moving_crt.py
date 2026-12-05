"""Exact triangular-index CRT search; all arithmetic uses Python integers."""
import argparse, json, math, sys
sys.set_int_max_str_digits(0)

def diff(m):
    s = str(m)
    return int(''.join(str(abs(ord(a)-ord(b))) for a,b in zip(s,s[1:])) or '0')

def roots(k):
    a, b = 2**(k+1), 5**k
    q = a*b
    r = a * (-pow(a, -1, b) % b)
    assert 0 < r < q-1 and r*(r+1) % q == 0
    return q, (0,q-1,r,q-1-r)

def run(K,C):
    tested = [0,0]
    hits = []
    for k in range(1,K+1):
        q, rs = roots(k)
        t = q//2
        for cls,r in enumerate(rs):
            for n in range(r, C*t+1, q):
                if n == 0: continue
                m = n*(n+1)//2
                assert m%t==0
                # Calculate from the shortened input, preserving the exact low edge.
                x = m//t
                g = 10*diff(x)+x%10
                d = (t//10)*g
                assert d < m
                tested[cls>=2] += 1
                y = math.isqrt(8*d+1)
                if y*y != 8*d+1: continue
                j=(y-1)//2
                assert j*(j+1)//2==d and diff(m)==d
                z = dict(k=k, n=n, m=m, d=d,j=j, input_class=cls)
                if k>=2:
                    M, jrs = roots(k-1)
                    z['output_class'] = jrs.index(j%M)
                    if cls>=2 and z['output_class']>=2:
                        if (j-n)%M == 0:
                            z['relation'] = [1,(j-n)//M]
                        else:
                            assert (j+n+1)%M==0
                            z['relation'] = [-1,(j+n+1)//M]
                hits.append(z)
    print(json.dumps(dict(K=K,C=C,pure_tested=tested[0],mixed_tested=tested[1],hits=hits),indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('K',type=int);p.add_argument('C',type=int);a=p.parse_args();run(a.K,a.C)
