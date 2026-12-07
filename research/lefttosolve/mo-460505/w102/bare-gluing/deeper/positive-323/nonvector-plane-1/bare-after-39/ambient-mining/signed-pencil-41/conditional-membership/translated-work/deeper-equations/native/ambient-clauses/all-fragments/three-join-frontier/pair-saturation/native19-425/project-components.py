"""Project a common translated-plane component onto its full normalized 2187-point row."""
from hashlib import sha256
from pathlib import Path
import json,sys
N=2187
def add(a,b):return sum(((a//p+b//p)%3)*p for p in (1,3,9,27,81,243,729))
initial=Path(sys.argv[1]).read_bytes();assert len(initial)==N*3481
graph=json.loads(Path(sys.argv[2]).read_text())
proven=[];inside_total=0;outside_total=0;max_union=0
for comp in graph['components']:
    rows=comp['marked_plane_offsets'];size=0;pos_added=neg_added=0;opposite=[];positions=[]
    for x in range(N):
        points=[(f,add(x,d)) for f,d in rows]
        states=[initial[f*N+y] for f,y in points]
        if 1 in states and 2 in states:
            opposite.append([x,points[states.index(1)],points[states.index(2)]])
        if 1 in states:
            size+=1;positions.append(x);pos_added+=states.count(0)
        if 2 in states:neg_added+=states.count(0)
    max_union=max(size,max_union);inside_total+=pos_added;outside_total+=neg_added
    proven.append({'root':comp['representative'],'planes':len(rows),'normalized_forced_points':positions,'new_positive_cells':pos_added,'new_exterior_cells':neg_added,'opposite':opposite})
out={'first_saturated_sha256':sha256(initial).hexdigest(),'components':proven,'maximum_normalized_plane_size':max_union,'new_distinct_positive_cells_from_geometric_component_transfers':inside_total,'new_distinct_exterior_cells_from_geometric_component_transfers':outside_total,'components_with_opposite_truths':sum(bool(x['opposite']) for x in proven),'components_exceeding_27':sum(len(x['normalized_forced_points'])>27 for x in proven)}
Path(sys.argv[3]).write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='components'}),flush=True)
