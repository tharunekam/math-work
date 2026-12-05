"""Exact integral projective distance and rotation-weighted geodesic counts."""
def chart(matrix):
    a,b,c,d=matrix
    if a*d-b*c!=1:
        raise ValueError('determinant one required')
    for left in (0,1):
        for right in (0,1):
            A,B,C,D=(a,b,c,d) if not left else (-c,-d,a,b)
            if right:
                A,B,C,D=B,-A,D,-C
            if max(A,B,C,D)<=0:
                A,B,C,D=-A,-B,-C,-D
            if min(A,B,C,D)<0:
                continue
            runs=[]
            while (A,B,C,D)!=(1,0,0,1):
                if B>=A and D>=C:
                    k=min(v//u for v,u in ((B,A),(D,C)) if u)
                    B,D=B-k*A,D-k*C
                    plus=True
                else:
                    assert A>=B and C>=D
                    k=min(v//u for v,u in ((A,B),(C,D)) if u)
                    A,C=A-k*B,C-k*D
                    plus=False
                assert k
                runs.append((plus,k))
            return left,tuple(reversed(runs)),right
    raise ValueError('no positive chart')


def weighted_distance(matrix, weights=(1,2)):
    """Result includes the projective distance and geodesic polynomial at each weight."""
    a,runs,b=chart(matrix)
    x,y=a,1-a
    p=[z**a for z in weights]
    q=[z**(1-a) for z in weights]
    for plus,k in runs:
        for _ in range(min(k,2)):
            if plus:
                q=[z*(v+(w if y==x-1 else 0)) for z,v,w in zip(weights,p,q)]
                y,x=x+2,x+1
            else:
                p=[z*(w+(v if x==y-1 else 0)) for z,v,w in zip(weights,p,q)]
                x,y=y+2,y+1
        skipped=max(k-2,0)
        x+=skipped
        y+=skipped
    return (y,tuple(q)) if b else (x,tuple(p))
