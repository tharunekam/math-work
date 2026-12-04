from fractions import Fraction
from math import lcm,comb
import json
import sys


def screen(data):
    q = data['q']; m=q+1; rows={int(k):v for k,v in data['rows'].items()}
    keys=sorted(rows); ix={k:i for i,k in enumerate(keys)}
    size=[rows[k] for k in keys]
    cols=sorted(data['columns'],key=lambda o:o['facets'])
    dsets=[[(ix[int(r)],t) for r,t in c['degrees'].items()] for c in cols]
    den=lcm(*range(5,m+1))
    rank_weight=[[s*t*(den//(4+t)) for t in range(m-3)] for s in size]
    fcap=comb(m-1,4)
    counts={'within_rational_size_cap':0,'passes_supported_row_bound':0,
            'passes_vertex_rank_bound':0}
    best=(0,1,None)
    kept=[]
    deg=[0]*len(keys)
    def dfs(start,choice,f,h,v):
        nonlocal best
        for i in range(start,len(cols)):
            f1=f+cols[i]['facets']
            if f1>fcap:
                break
            h1=h; v1=v
            for ri,t in dsets[i]:
                u=deg[ri]
                if u==0:
                    h1+=size[ri]
                v1+=rank_weight[ri][u+t]-rank_weight[ri][u];deg[ri]+=t
            counts['within_rational_size_cap']+=1
            if m*f1 <= (m-4)*h1:
                counts['passes_supported_row_bound']+=1
                if best[0]==0 or v1*best[1]<best[0]*f1:
                    best=(v1,f1,choice+[i])
                if 2*v1<den*f1:
                    counts['passes_vertex_rank_bound']+=1
                    if len(kept)<20:
                        kept.append({'orbits':[cols[j]['key'] for j in choice+[i]],'f':f1,'h':h1,
                                     'degrees':[u for u in deg]})
            dfs(i+1,choice+[i],f1,h1,v1)
            for ri,t in dsets[i]:
                deg[ri]-=t
    dfs(0,[],0,0,0)
    rate=Fraction(best[0],den*best[1])
    return {'q':q,'vertex_count':m,'four_subset_orbits':len(rows),'five_subset_orbits':len(cols),
            'counts':counts,'minimum_surviving_lex_rank_fraction':str(rate),
            'minimizer':[cols[j]['key'] for j in best[2]],'first_survivors':kept}


if __name__=='__main__':
    print(json.dumps(screen(json.load(open(sys.argv[1]))),indent=2))
