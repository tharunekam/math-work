from incidence import *
import json
POOL=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(2,2),(4,2))
if __name__=='__main__':
    results=[]
    for k in range(1,5):
        for S in combinations(POOL,k):
            d={'support':S,'ranks':split(S),'costs':{str(b):[[str(x[0]),x[1]] for x in costs(S,*b)] for b in BASES}}
            results.append(d)
    with open('support_receipts.json','w') as f:json.dump(results,f,indent=2)
    print('PASS',len(results),'supports;',2*len(results),'rank bounds;',4*len(results),'base incidence profiles')
