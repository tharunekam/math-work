"""Independent audit of each of the 1,093 weighted hyperplane margins of a named coordinate example."""
import json,itertools,sys
from pathlib import Path
from verify_partial_chart import coords,ray
from collections import Counter
def check(o):
    pts=list(map(coords,o['projective_points']));weight=[4]*3+[1]*9+[3]*2+[12]+[3]*23
    stats=Counter();bad=[]
    for n in itertools.product(range(3),repeat=7):
        if not any(n)or ray(n)!=n:continue
        inside={i for i,v in enumerate(pts)if sum(x*y for x,y in zip(v,n))%3==0}
        W=sum(weight[i] for i in inside);assert (W-24)%3==0
        k=(W-24)//3; known=sum(set(b)<=inside for b in o['plane_short_labels'])
        stats[k]+=1
        if not known<=k<=17:bad.append([sum(v*3**i for i,v in enumerate(n)),k,known])
    assert sum(stats.values())==1093
    return {'histogram_of_required_host_counts':sorted(stats.items()),'violations_of_nonnegative_capacity_or_known_hosts_or_upper_17':bad}
if __name__=='__main__':
    for name in sys.argv[1:]:
        o=json.load(open(name));audit=check(o);print(name,len(audit['violations_of_nonnegative_capacity_or_known_hosts_or_upper_17']),audit['histogram_of_required_host_counts'])
        Path(name.replace('.json','-weighted-check.json')).write_text(json.dumps(audit,separators=(',',':'))+'\n')
