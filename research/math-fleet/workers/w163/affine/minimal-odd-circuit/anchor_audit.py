from random import Random
from affine_feasibility import gap

def freiman_gap(X):
    from affine_feasibility import insert
    from itertools import combinations
    X=sorted(X); b={}; rel={}; seen={}
    for x in X: insert(b, (x<<1)|1)
    for i,j in combinations(range(len(X)),2):
        d=X[i]^X[j]; m=(1<<i)|(1<<j)
        if d in seen: insert(rel,m^seen[d])
        else: seen[d]=m
    return len(X)-len(b)-len(rel)

def main():
    rng=Random(16320261205)
    counts={'tested':0,'nonzero_cycle_space':0,'six_point_bad_fibers':0,'local_infeasible_skipped':0}
    # W=F2^4, one private bit on each side, independent displacement.
    C={0,1,2,4,8,15}; W=set(range(16))
    assert freiman_gap(C)==1
    for i in range(24):
        # Each side has a full anchor coset and a partial coset. Ensure at least
        # one nonrigid cross matching per instance by using a common six-circuit.
        a0=rng.randrange(2)*16; b0=rng.randrange(2)*32
        ta=rng.randrange(16); tb=rng.randrange(16)
        A={a0^x for x in W}|{a0^16^ta^x for x in C}
        B={64^b0^x for x in W}|{64^b0^32^tb^x for x in C}
        # Add random points to at most one partial fiber, preserving the cross intersection C.
        if i%3==1:
            A.update(a0^16^ta^x for x in rng.sample(list(W-C),rng.randrange(1,5)))
        elif i%3==2:
            B.update(64^b0^32^tb^x for x in rng.sample(list(W-C),rng.randrange(1,5)))
        d=a0^16^ta^64^b0^32^tb
        X={x for x in A if x^d in B}
        assert len(X)==6 and freiman_gap(X)==1
        if gap(A)[2] or gap(B)[2]:
            counts['local_infeasible_skipped']+=1; continue
        c,_,bad=gap(A|B); assert bad is None,(i,hex(bad))
        counts['tested']+=1; counts['nonzero_cycle_space']+=bool(c);counts['six_point_bad_fibers']+=1
    print(counts)
if __name__=='__main__':main()
