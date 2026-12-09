"""Exact square-residue certificate and independent finite bands 7,8 replay."""
from replay import band, brute
import json
M=443520
PAIRS={33:[[7,3],[13,6],[17,4],[19,9],[23,11],[29,14],[31,5],[43,7],[67,33],[71,35],[97,24],[127,7],[211,105],[641,32],[769,192],[3457,288],[7681,1920]],41:[[5,2],[7,3],[11,5],[13,6],[19,9],[23,11],[29,14],[31,5],[37,18],[43,7],[67,33],[89,11],[97,24],[151,15],[193,48],[257,8],[353,44],[449,112],[641,32],[7681,1920],[10753,896]]}
def run():
    residues={}
    for u,ps in PAIRS.items():
        D=u*(9*u-256)
        vals=list(range(M))
        trace=[]
        for p,o in ps:
            assert M%o==0 and pow(4,o,p)==1
            squares={r*r%p for r in range(p)}
            good={j for j in range(o) if (D*pow(4,j,p)+u)%p in squares}
            vals=[j for j in vals if j%o in good]
            trace.append({'p':p,'o':o,'residue_count':len(vals)})
        assert vals==[M-4]
        residues[str(u)]={'D':D,'trace':trace,'final':vals}
    finite={}
    for h in range(6,32):
        a={c:band(h,c) for c in (7,8)}
        b=brute(h,8)
        assert all(a[c]==b[c] for c in (7,8))
        if h>=11:assert not any(a.values())
        finite[str(h)]={str(c):[[str(s),str(t)] for s,t in rows] for c,rows in a.items()}
    return {'modulus':M,'residues':residues,'finite_bands':finite}
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
