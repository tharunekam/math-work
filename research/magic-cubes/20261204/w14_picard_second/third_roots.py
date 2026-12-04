from pathlib import Path
from math import gcd
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'global_after6'))
import all_axis_branch as chk
from all_axis_branch import W,div
def data(t,M,family,index):
    pairs=[(0,1,2),(0,2,1),(1,2,0)]
    f=(t*t-81)*(t*t+15)%M;d=(-12*f)%M;c=2304*f*f%M
    if gcd(f,M)!=1:raise ValueError
    def iso(x,y):
        X=(x+div(4*c,x*x,M))%M;Y=(y*(1-div(8*c,x**3,M)))%M
        return div(Y-36*d,6*X,M),div(Y+36*d,6*X,M)
    def row(t):
        x=4*(t-9)*(t-3)*(t*t+15)%M;y=8*(t-9)*(t*t+15)*(t**3-9*t*t+21*t-81)%M
        return iso(x,y)
    rows=[row(t),row(-t),iso(f,(t*t-33)*f)]
    i,j,k=pairs[index];a,b,c=rows[i],rows[j],rows[k]
    D=(a[0]**3-b[0]**3)%M
    if gcd(D,M)!=1:raise ValueError
    return D,(c[0]**3-b[0]**3)%M,W(a[0],b[0],D,M),W(a[1],b[1],D,M)
if __name__=='__main__':
    chk.here=here;chk.CAPS=[[35,45,45]];chk.pair=data;chk.run(0,int(sys.argv[1]))
