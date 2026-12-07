from fractions import Fraction as F
from itertools import product
import json

def main():
    total=0
    for ay,ay0,az,az0,yz,yz0,y0z,y0z0 in product((0,1),repeat=8):
        parities=(ay^az^yz, ay^az0^yz0, ay0^az^y0z, ay0^az0^y0z0)
        assert (yz^yz0^y0z^y0z0)==(parities[0]^parities[1]^parities[2]^parities[3])
        assert (az^az0^y0z^y0z0)==(parities[2]^parities[3])
        total+=1
    cols=[{'A0':0},{'A1':0,'B1':1,'X1':2},{'B0':1},{'A2':2,'B2':1,'X2':0}]
    pairs=[('A0','B0'),('A0','B1'),('A0','B2'),('A1','B0'),('B0','A2'),
        ('A1','B2'),('B1','A2'),('X1','X2')]
    lookup={k:(i,v) for i,part in enumerate(cols) for k,v in part.items()}
    for a,b in pairs:
        (i,x),(j,y)=sorted([lookup[a],lookup[b]])
        assert i<j and (y-x)%3==1
    assert F(1,3)+1+F(7,3)==F(11,3)
    assert F(11,3)+F(7,3)==6
    print(json.dumps({'unconditional_bit_assignments':total,'cross_interface_edges':len(pairs),
        'relative_edit_bound':'U_0+6*e^(1/3)','integrated_degree_shortfall_bound':'e+2*edit'},sort_keys=True,indent=2))

if __name__=='__main__':main()
