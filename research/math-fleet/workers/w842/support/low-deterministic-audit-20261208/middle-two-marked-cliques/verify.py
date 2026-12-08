import json
m,c,a,b,r,s = 26093,1070837,1015,1055,3,4
p=(0,0,0,1,2)
C=lambda n:n*(n-1)//2
assert a*b+C(r)+C(s)+len(set(p))==c
checks=0
for j in range(r+1):
    for k in range(s+1):
        for u in range(a-r+1):
            x=j+u
            for v in range(b-s+1):
                y=k+v
                roles=[p[0]]
                if x: roles.append(p[1])
                if y: roles.append(p[2])
                if x>=2 and u: roles.append(p[3])
                if y>=2 and v: roles.append(p[4])
                assert x*y+C(j)+C(k)+len(set(roles))!=m
                checks+=1
print(json.dumps(dict(m=m,c=c,counts_checked=checks,forbidden=0)))
