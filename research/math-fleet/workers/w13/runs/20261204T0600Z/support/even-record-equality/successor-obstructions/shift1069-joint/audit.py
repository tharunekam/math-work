import json
F=lambda p:1008*p*p-1
G=lambda p:1008*p*p+5
N=lambda p:452*(504*p*p+1)**2+52
A=lambda p:336*p*p+1
L=lambda p:12*p-1
M=lambda p:12*p+1
assert all(G(p)%113 for p in range(113))
assert all(G(p)%19 for p in range(19))
res={str(k):[p for p in range(17) if N(p)%17==k] for k in (13,15)}
assert res=={'13':[1,16],'15':[4,13]}
for k,ps in res.items():
 for p in ps:assert F(p)%17!=0 and (G(p)%17==0)==(k=='15')
roots25={name:[p for p in range(25) if f(p)%25==0] for name,f in [('A',A),('L',L),('M',M)]}
assert roots25=={'A':[3,22],'L':[23],'M':[2]}
assert N(1)%64==56 and N(1)%9==0
assert all(N(p)%7==0 for p in range(7))
assert all(N(p)%5==0 for p in (2,3)) and all(N(p)%11==0 for p in (3,5)) and N(3)%13==0
print(json.dumps({'no_G_roots_113':113,'no_G_roots_19':19,'residue_17_parameter_classes':res,'distinct_roots_mod25':roots25,'wheel_selected_roots_checked':True,'N1_mod64':N(1)%64},sort_keys=True,separators=(',',':')))
