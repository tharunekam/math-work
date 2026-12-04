"""Direct checks on arithmetic witnesses, seed pool coverage and infinite example."""
import json,itertools,math
from pathlib import Path
from join import pair_lifts
base=Path(__file__).parent
def run():
    counted=0;models=set()
    for row in json.loads((base/'chords.json').read_text()):
        for curve in row['models_with_new_marks']:
            abc=curve['abc'];XS=curve['marks_with_ordinates']
            assert len(set(abc))==3 and min(abc)>0 and len(XS)==3 and min(map(int,XS))>0
            for t,y in XS.items():
                assert math.prod(1+c*int(t) for c in abc)==y*y
                counted+=1
            models.add(tuple(abc))
    assert len(models)==23
    compared=0;cap=20000
    for seed,xs in [((3,38,245),(3,40,458)),((1,11,50),(7,34,48))]:
        for z in (xs[0],xs[2] if xs[1]==40 else xs[1]):
            x=40 if xs[1]==40 else 48
            for c in seed:
                got,info=pair_lifts(x,z,c,cap);x0,x1=sorted([x,z]);k,l=info['k'],info['l']
                truth=[d for d in range(1,cap+1) if all((1+t*d)%u==0 and math.isqrt((1+t*d)//u)**2==(1+t*d)//u for t,u in [(x0,k),(x1,l)])]
                assert truth==got;compared+=1
    S=((229841,1057680),(49946,229841))
    assert 17*S[0][0]**2-360*S[1][0]**2==17
    assert 360*S[1][1]**2-17*S[0][1]**2==360
    assert 17*S[0][0]*S[0][1]==360*S[1][0]*S[1][1]
    def step(L,M):
        for _ in range(10):L,M=S[0][0]*L+S[0][1]*M,S[1][0]*L+S[1][1]*M
        return L,M
    columns=[step(1,0),step(0,1)]
    finite_matrix=[[columns[j][i]%2400 for j in range(2)] for i in range(2)]
    assert finite_matrix==[[1,0],[1060,1]]
    L,M=2057,447; digits=[]
    for _ in range(5):
        assert 360*M*M-17*L*L==7 and (L*L-1)%48==0
        c=(L*L-1)//48;t=(c-51)//50
        assert c%50==1 and t>48
        for u,y in [(34,945*M),(48,343*L),(t,(c-1)*(c-50)//50)]:
            assert (1+u)*(1+50*u)*(1+c*u)==y*y
        digits.append(len(str(c)));L,M=step(L,M)
    return {'verified_mark_ordinates':counted,'distinct_positive_models':len(models),'complete_pair_pools_directly_compared_to_20000':compared,'first_five_c_decimal_lengths':digits,'S10_mod2400':finite_matrix}
if __name__=='__main__':print(json.dumps(run(),indent=2))
