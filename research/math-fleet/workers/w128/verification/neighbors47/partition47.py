"""Partition the complete capped search for cardinality >=17 into bounded local classifiers."""
from collections import Counter
import gzip,json
from pathlib import Path
here=Path(__file__).resolve().parent
caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18]
ends=[[(1<<(i-d))|(1<<(i-2*d))|(1<<(i-3*d)) for d in range(1,i//3+1)] for i in range(32)]
def plan(node_limit=800,mask_limit=6):
    def walk(i,code,k):
        if i==32 or caps[32-i]+k<17:
            count=int(i==32 and k>=17);nums=[code] if count else []
            return 1,count,[(i,code,1,nums)]
        s1,c1,left=walk(i+1,code,k)
        if all(t&code!=t for t in ends[i]):
            s2,c2,right=walk(i+1,code|1<<i,k+1)
        else:s2,c2,right=0,0,[]
        nodes=s1+s2+1;count=c1+c2
        if nodes<=node_limit and count<=mask_limit:
            nums=[m for _,_,_,v in left+right for m in v]
            return nodes,count,[(i,code,nodes,nums)]
        return nodes,count,left+right
    total,count,buckets=walk(0,0,0)
    data=json.loads(gzip.decompress((here/'near47-cases.json.gz').read_bytes()))
    expected=sorted(m for m,t in data['width32_at_least17'])
    actual=[m for i,p,n,vals in buckets for m in vals]
    assert sorted(actual)==expected and count==len(actual)==8081
    assert all(n<=node_limit and len(vals)<=mask_limit and all(m%(1<<i)==p for m in vals) for i,p,n,vals in buckets)
    zero=sum(not vals for _,_,_,vals in buckets)
    return {'total_search_nodes':total,'dense_masks':count,'bucket_count':len(buckets),'empty_buckets':zero,
        'nonempty_buckets':len(buckets)-zero,'max_search_nodes':max(n for _,_,n,_ in buckets),
        'max_mask_count':max(len(v) for *_,v in buckets),'depth_histogram':dict(sorted(Counter(i for i,*_ in buckets).items())),
        'buckets':buckets}
if __name__=='__main__':
    result=plan()
    (here/'prefix-plan.json.gz').write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    print({k:v for k,v in result.items() if k!='buckets'})
