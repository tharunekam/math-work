"""Verify the four specialized inputs on the new negative-Pell sequence."""
from math import prod,isqrt
import json,sys

X,S=117,37
for i in range(int(sys.argv[1])):
    t,res=divmod(X-7,10)
    assert res==0 and X*X-10*S*S==-1 and S*S==10*t*t+14*t+5
    b=18*t+11;c=1+(t+1)*b
    marks=[t,14*t+9-4*S,9*t+4,14*t+9+4*S]
    assert 0<marks[0]<marks[1]<marks[2]<marks[3]
    root=[]
    for x in marks:
        z=(1+x)*(1+b*x)*(1+c*x)
        y=isqrt(z)
        assert y*y==z
        root.append([x,y])
    print(json.dumps([[1,b,c],root,{'t':t,'s':S}],separators=(',',':')))
    X,S=721*X+2280*S,228*X+721*S
