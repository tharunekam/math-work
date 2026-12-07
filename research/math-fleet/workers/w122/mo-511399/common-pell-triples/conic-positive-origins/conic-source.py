import json,math
rows=[]
def record(a,b,c,parameters,values):
    assert len(set(values))==4
    marks=[]
    for v in values:
        Y=(1+a*v)*(1+b*v)*(1+c*v);y=math.isqrt(Y);assert y*y==Y and v>0
        marks.append([str(v),str(y)])
    rows.append({'abc':list(map(str,(a,b,c))),'parameter':{k:str(v) for k,v in parameters.items()},'marks':marks})
r,s=1,1
for i in range(1,17):
    r,s=2*r+3*s,r+2*s
    h=(r*r-1)//4
    assert r*r-3*s*s==-2 and 4*h+1==r*r
    if i<4:continue
    c=36*h*h+48*h+13
    record(1,4,c,{'h':h,'v':r,'s':s},[h,3*h+2,9*h*h+12*h+2,12*h*h+12*h+2])
f,g=0,1
for n in range(1,61):
    f,g=g,f+g
    if n<8 or n%2 or f%2==0:continue
    h=(f*f-1)//2;w=2*g-f
    assert w*w-5*f*f==4 and w*w==10*h+9
    c=25*h*h+35*h+11
    record(1,2,c,{'h':h,'v':f,'w':w},[4,h,5*h+4,(c-3)//2])
open('conic-source.json','w').write(json.dumps(rows,separators=(',',':'))+'\n')
with open('conic-coeffs.txt','w') as out:
    for row in rows:print(*row['abc'],file=out)
print(len(rows),max(len(row['abc'][2]) for row in rows))
