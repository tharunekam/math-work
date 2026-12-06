import importlib.util,json,math
from pathlib import Path
R=Path(__file__).resolve().parent
def source(name):
 spec=importlib.util.spec_from_file_location(name,R/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def main():
 m=source('degree-budget');c=source('local-capacity'); lower={}
 for p in m.lists(16,0,89,226):
  h=226-sum(math.comb(d,2)for d in p)
  bs=[m.least_blanks(p,i)for i in range(16)];r=lower.setdefault(h,[0,16]);r[0]+=1;r[1]=min(r[1],min(bs))
 assert set(lower)==set(range(22))
 assert all(b>=1 for n,b in lower.values())
 assert all(lower[h][1]>=2 for h in range(13,22))
 for b,want in [(0,227),(1,214),(2,205)]:assert c.smallest(b,62)[0]==want
 assert sum(1 for h in lower for _ in range(lower[h][0]))==sum(n for n,_ in lower.values())
 assert [math.comb(16-t,2)-(31-max(2*t-math.comb(t,2),t)) for t in [1,2,3]]==[76,63,50]
 print(json.dumps({'total_degree_multisets':sum(n for n,_ in lower.values()),'minimum_total_forks_at_b0':227,'minimum_total_forks_at_b1':214,'residual_h':list(range(17,22)),'minimum_arcs_15_14_13':[76,63,50]},sort_keys=True))
if __name__=='__main__':main()
