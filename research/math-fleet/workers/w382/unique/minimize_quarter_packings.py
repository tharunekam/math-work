"""Choose a minimum-cost dictionary of quarter hole packings by a bipartite cut."""
from collections import defaultdict,deque
import csv,gzip,json
from hashlib import sha256
from pathlib import Path

class Cut:
    def __init__(self):self.edges=[]
    def node(self):self.edges.append([]);return len(self.edges)-1
    def add(self,a,b,c):
        i,j=len(self.edges[a]),len(self.edges[b]);self.edges[a].append([b,c,j]);self.edges[b].append([a,0,i])
    def distances(self,s):
        level=[-1]*len(self.edges);level[s]=0;q=deque([s])
        while q:
            a=q.popleft()
            for b,c,_ in self.edges[a]:
                if c and level[b]<0:level[b]=level[a]+1;q.append(b)
        return level
    def flow(self,s,t):
        total=0
        while True:
            level=self.distances(s)
            if level[t]<0:return total,{i for i,d in enumerate(level) if d>=0}
            cur=[0]*len(self.edges)
            def send(a,room):
                if a==t:return room
                while cur[a]<len(self.edges[a]):
                    edge=self.edges[a][cur[a]];b,c,back=edge
                    if c and level[b]==level[a]+1:
                        used=send(b,min(room,c))
                        if used:edge[1]-=used;self.edges[b][back][1]+=used;return used
                    cur[a]+=1
                return 0
            while (sent:=send(s,10**15)):total+=sent

root=Path(__file__).resolve().parent/'biclique_verified'
reference=json.loads(gzip.decompress((root/'independent-packing/quarter-packings.json.gz').read_bytes()))
all_rows={(r['w'],r['m']):r['rows'] for r in reference['entries']}
omit={(e,x,y) for e,x,y,_,_ in reference['after_packings']}
raw=sorted({(int(r['even']),int(r['left']),int(r['right']),int(r['uniform'])-17) for r in csv.DictReader((root/'nontrivial-closures.tsv').open(),delimiter='\t')})
pairs={(x,y,d) for e,x,y,d in raw if (e,x,y) not in omit}
keys={(23,x) for x,y,d in pairs}|{(22,y) for x,y,d in pairs}

def solve(row_weight,entry_weight):
    g=Cut();s,t=g.node(),g.node();node={};inf=10**12
    for key in sorted(keys):
        w,m=key;u=min(14 if w==23 else 13,m.bit_count());base=m.bit_count()-u
        max_saved=max(0,len(all_rows.get(key,()))-base)
        for i in (1,2):
            v=g.node();node[(w,m,i)]=v
            cost=(row_weight*(base+1)+entry_weight if i==1 else row_weight) if i<=max_saved else inf
            if w==23:g.add(s,v,cost)
            else:g.add(v,t,cost)
        a,b=node[w,m,1],node[w,m,2]
        g.add(a,b,inf) if w==23 else g.add(b,a,inf)
    for x,y,d in pairs:
        for i in range(1,d+1):g.add(node[23,x,i],node[22,y,d+1-i],inf)
    flow,reachable=g.flow(s,t);assert flow<inf
    entries=[];values={}
    for w,m in sorted(keys):
        flags=[(node[w,m,i] not in reachable) if w==23 else (node[w,m,i] in reachable) for i in (1,2)]
        assert not flags[1] or flags[0];d=sum(flags);u=min(14 if w==23 else 13,m.bit_count());values[w,m]=u-d
        if not d:continue
        required=m.bit_count()-values[w,m];rows=all_rows[w,m][:required];assert len(rows)==required
        used=0
        for a,step in rows:
            mask=sum(1<<(a+j*step) for j in range(4));assert step>0 and a+3*step<w and mask&m==mask and not used&mask;used|=mask
        entries.append({'w':w,'m':m,'upper':values[w,m],'rows':rows})
    failed=[(e,x,y) for e,x,y,d in raw if values.get((23,x),min(14,x.bit_count()))+values.get((22,y),min(13,y.bit_count()))>17]
    assert set(failed)==omit
    nr=sum(len(r['rows']) for r in entries);assert flow==len(entries)*entry_weight+nr*row_weight
    return entries,{'entries':len(entries),'rows':nr,'entry_weight':entry_weight,'row_weight':row_weight,'max_flow_equals_cut_weight':flow}

entries,rows_first=solve(10000,1);alt,entries_first=solve(1,10000)
body=(json.dumps({'entries':entries,'residuals':sorted(omit)},separators=(',',':'))+'\n').encode();(root/'minimum-quarter-packings.json.gz').write_bytes(gzip.compress(body,compresslevel=6,mtime=0))
record={'nontrivial_closures':len(raw),'distinct_nonexceptional_constraints':len(pairs),'residuals':len(omit),'minimum_rows_then_entries':rows_first,'minimum_entries_then_rows':entries_first,'raw_sha256':sha256(body).hexdigest(),'previous_entries':len(all_rows),'previous_rows':sum(len(z) for z in all_rows.values()),'kernel_checked':False};(root/'minimum-quarter-packings-audit.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
