"""Pull a strict LRAT on the residual variables back to the actual 278-cell guarded instance."""
import json,sys
from pathlib import Path
def lift(problem, source, destination):
    m=json.loads(Path(problem).read_text());guard=m['guard'];origin=21602;id=origin+len(guard);defs={};var=m['variables']
    units=list(range(origin+1,id+1));indices=[];cache={}
    def rowtext(xs): return ' '.join(map(str,xs))
    with open(destination,'w') as f:
        def emit(r,hs):
            nonlocal id
            id+=1;f.write(str(id)+' '+(rowtext(r)+' ' if r else '')+'0 '+rowtext(hs)+' 0\n');return id
        for e in m['extra_global_rows']:
            assert e['hints']
            defs[e['source']]=emit(e['row'],e['hints'])
        for b in m['boundary_forces']:
            units.append(emit([b['x']],units+b['hints']))
        for source_id in m['origins']:indices.append(source_id if source_id<=origin else defs[source_id])
        base=len(indices)
        with open(source) as tape:
            for line in tape:
                t=line.split()
                if len(t)<3 or t[1]=='d':continue
                w=list(map(int,t));k=w.index(0);h=w[k+1:-1]
                assert w[-1]==0 and all(0<n<w[0] for n in h)
                r=[(1 if x>0 else -1)*var[abs(x)-1] for x in w[1:k]]
                hh=[indices[n-1] if n<=base else cache[n] for n in h]
                cache[w[0]]=emit(r,units+hh)
    return {'original':origin,'guard':guard,'fixed_units_after_source':len(units),'projected_source_rows':base,'lifted_steps':len(cache),'last_guarded_id':id}
if __name__=='__main__':
    print(json.dumps(lift(*sys.argv[1:])))
