from fractions import Fraction
import itertools,json,pathlib
p=pathlib.Path(__file__).resolve().parent
def F(t):return t*(t*t-1)*(t*t-4)
def D(t):return 9*t**6+96*t**5-300*t**3+96*t+324
cells=set()
for x,y in itertools.product(range(343),repeat=2):
    if (F(y)-6*F(x))%343:continue
    if x%7==0 and y%7==0:continue
    inv=x%7==0
    t=(x*pow(y,-1,343)if inv else y*pow(x,-1,343))%343
    u,v=(t,1) if inv else (1,t)
    k=y if inv else x
    z=(2*(v**5-6*u**5)*k*k-5*(v**3-6*u**3))%343
    h=2 if not inv and t%7==6 else 1
    cells.add((int(inv),h,t%7**h,z%7**h))
# Both original centers may be multiples of 7. Write x=k u,y=k v with min(v7(u),v7(v))=0.
# The divided equation then fixes the finite direction modulo 49 and the ordinate at the thickness-two node.
for k in range(0,343,7):
 for t in range(343):
    if ((t**5-6)*k**4-5*(t**3-6)*k*k+4*(t-6))%343:continue
    z=(2*(t**5-6)*k*k-5*(t**3-6))%343
    assert t%7==6
    cells.add((0,2,t%49,z%49))
s=sorted(cells);print('signed6='+str([list(v)for v in s])+';')
