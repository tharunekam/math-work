# Transform the independently agreed pair-frontier JSON into a text input for C++.
import json
P=[[396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,299],[396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,388]]
def neg(a):return sum((-(a//3**i)%3)*3**i for i in range(6))
for i,S in enumerate(P):
 d=json.load(open(f'independent-frontier-{i}.json'));E=d['candidates'];F=sorted({0}|set(S)|{neg(x) for x in S});K=S[:4]+S[14:];forced={tuple(x[:2]) for x in d['forced']};edges=[e for e in d['edges'] if tuple(e) not in forced]
 with open(f'zero-input-{i}.txt','w') as f:
  print(len(E),*E,file=f);print(len(F),*F,file=f);print(*K,file=f);print(len(edges),file=f)
  for r,t in edges:print(r,t,file=f)
