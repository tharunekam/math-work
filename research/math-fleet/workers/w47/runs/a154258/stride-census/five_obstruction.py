"""Check every starting state and stride that is divisible by 4 and coprime to 5."""
import json
v=[];x,y=0,1
while not v or (x,y)!=(0,1):
    v.append(x);x,y=y,(x+y)%5
assert len(v)==20
strides=[D for D in range(20) if D%4==0 and D%5]
count=0
for s in range(20):
    for D in strides:
        values={v[(s+i*D)%20] for i in range(5)}
        assert values==set(range(5))
        for t in range(20):
            assert {(a+v[t]**2)%5 for a in values}==set(range(5))
            count+=1
print(json.dumps(dict(period=len(v),strides=strides,complete_index_and_stride_cases=count,prime=5)))
