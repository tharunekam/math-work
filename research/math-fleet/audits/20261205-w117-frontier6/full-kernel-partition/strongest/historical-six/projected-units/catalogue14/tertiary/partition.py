from collections import defaultdict
from pathlib import Path
import gzip, json, sys
source, output, part = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
doc = json.loads(gzip.decompress(source.read_bytes()))
n=doc['original_rows']; goals=doc['targets']; steps=doc['steps']
assert (n,len(goals),len(steps),doc['hints'])==(21602,100,6493,281476)
parents=list(range(len(goals)))
def top(i):
    while parents[i]!=i:
        parents[i]=parents[parents[i]]
        i=parents[i]
    return i
owner={}
for k,g in enumerate(goals):
    pending=[g['clause_id']]; seen=set()
    while pending:
        i=pending.pop()
        if i<=n or i in seen:continue
        seen.add(i)
        if i in owner:parents[top(k)]=top(owner[i])
        else:owner[i]=k
        pending.extend(steps[i-n-1][1])
components=defaultdict(lambda:[set(),[]])
for i,k in owner.items():components[top(k)][0].add(i)
for k,g in enumerate(goals):components[top(k)][1].append(k)
buckets=[[set(),[]] for _ in range(8)]
for c,gs in sorted(components.values(),key=lambda x:(-len(x[0]),min(x[1]))):
    b=min(range(8),key=lambda i:(len(buckets[i][0]),i))
    buckets[b][0].update(c);buckets[b][1].extend(gs)
assert sum(len(c) for c,_ in buckets)==len(steps) and sum(len(g)for _,g in buckets)==len(goals)
chosen,requested=buckets[part]
ids=sorted(chosen);remap={s:n+i+1 for i,s in enumerate(ids)}
newsteps=[[steps[s-n-1][0],[h if h<=n else remap[h] for h in steps[s-n-1][1]]]for s in ids]
project=dict(doc,steps=newsteps,targets=[dict(goals[g],clause_id=remap[goals[g]['clause_id']]) for g in sorted(requested)],step_count=len(newsteps),hints=sum(len(h)for _,h in newsteps),shard=part)
output.write_text(json.dumps(project,separators=(',',':'))+'\n')
print(json.dumps({'part':part,'goals':len(requested),'steps':len(ids),'hints':project['hints'],'all_parts':[[len(c),len(g)]for c,g in buckets]}))
