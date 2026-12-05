"""Emit a SAT instance for a 4-AP-free subset of the first n integers having at least k members."""
import argparse, itertools
def formula(n,k):
    clauses = []
    fresh=n
    def variable():
        nonlocal fresh
        fresh+=1
        return fresh
    for d in range(1, (n-1)//3+1):
        clauses.extend([-(x+j*d) for j in range(4)] for x in range(1,n-3*d+1))
    # The previous row indicators encode every reachable threshold, in both directions.
    # Base indicators are constants and are simplified before writing a clause.
    def emit(xs):
        if any(x is True for x in xs):return
        clauses.append([x for x in xs if x is not False])
    def neg(x):return not x if isinstance(x,bool) else -x
    prev=[True]+[False]*k
    for x in range(1,n+1):
        row=[True]
        for j in range(1,k+1):
            if j>x:row.append(False);continue
            z=variable();a,b=prev[j],prev[j-1]
            # z iff a or (b and x).
            emit([neg(a),z]); emit([neg(b),-x,z]); emit([-z,a,b]); emit([-z,a,x])
            row.append(z)
        prev=row
    emit([prev[k]])
    return fresh,clauses
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('n',type=int);p.add_argument('k',type=int);a=p.parse_args()
    v,cl=formula(a.n,a.k)
    print('p cnf',v,len(cl))
    for c in cl:print(*c,0)
