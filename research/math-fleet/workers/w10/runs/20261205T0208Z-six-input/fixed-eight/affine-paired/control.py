"""Calibrate the shifted search on the published 666 input and the genuine identity M=1."""
from affine import *
def main():
    z,c,r,s,branch,j,t=next(row for row in params(10**8) if row[-1]==3771)
    shift=666-3*r-2*z
    N,d,g,R,cap=coeff(3,2,shift)
    assert cap and z<=cap
    rows=[];poss=[];total=0
    for z,c,r,s,branch,j,t in params(cap):
        v=model(z,c,r,s,branch,j,t,3,2,shift)
        if v is None:continue
        total+=1
        marks,F,G=v;assert F*G==val(N,z)
        if square(F) or square(G):
            rows.append(dict(t=t,X=marks[-2:],separate=[isqrt(i) if square(i) else None for i in [F,G]]))
            if square(F) and square(G) and len(set(marks))==6:poss.append(marks)
    assert dict(t=3771,X=[666,60332895],separate=[259474339,None]) in rows
    N,d,g,R,cap0=coeff(1,0,0);assert not R and cap0 is None
    return dict(m=3,l=2,B=shift,cutoff=cap,positiveCases=total,oneOrBothSquare=rows,six=poss,knownPolynomialSquare=dict(m=1,l=0,b=0,d=d,g=g))
if __name__=='__main__':print(json.dumps(main(),separators=(',',':')))
