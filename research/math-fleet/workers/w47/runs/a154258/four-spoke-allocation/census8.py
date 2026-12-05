from shearer import *
import json
if __name__=='__main__':
    pool=(7,11,13,17,19,23,29,31)
    results=[]
    for qs in combinations(pool,4):
        for s,t in [(2,0),(4,0),(2,2),(4,2)]:
            P=certificate(qs,s,t)
            supports=tuple(S for S in subsets(qs) if S)
            weights=[sum((a[0] for a in costs(S,s,t)),Q(0)) for S in supports]
            results.append({'qs':qs,'s':s,'t':t,'positive':all(x>0 for x in P.values()),'full':str(P[qs]),'weights':[str(w) for w in weights]})
    with open('census.json','w') as f:json.dump(results,f,indent=2)
    print('PASS',sum(r['positive'] for r in results),'OF',len(results),flush=True)
    print('FAILED',[(r['qs'],r['s'],r['t'],r['full']) for r in results if not r['positive']],flush=True)
