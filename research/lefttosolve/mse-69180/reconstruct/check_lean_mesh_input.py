"""Verify each rendered face-used vertex against the convex-hull input geometry."""
import argparse
from fractions import Fraction
from itertools import islice
from pathlib import Path
import hashlib
import json
import re

HERE=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def from_eighths(v):return tuple(tuple(Fraction(x,8) for x in p) for p in v)
def vef(s):return tuple((Fraction(a),Fraction(b)) for b,a in re.findall(r'\(([-\d/]+),([-\d/]+)\)',s))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('native_mesh_dump',type=Path)
    args=parser.parse_args()
    input_file=HERE.parent/'lean'/'data'/'solid-phi4.json'
    native=HERE/'Perkel-57.vZome'
    manifest=json.loads((HERE/'Perkel-57-reopen.json').read_text())
    assert digest(native)==manifest['sha256'] and digest(args.native_mesh_dump)==manifest['exact_stock_mesh_tsv_sha256']
    world=json.loads(input_file.read_text())
    cc={from_eighths(v):i for i,v in enumerate(world['nodeCoordinates8'])}
    rods={(e['u'],e['v']):e for e in world['rods']}
    connectors={from_eighths(v) for v in world['connectorVertices8']}
    total=0; origins=set(); edges=set()
    with args.native_mesh_dump.open() as stream:
        for line in stream:
            tag,*coords,count=line.strip().split('\t')
            vertices=[vef(q) for q in islice(stream,int(count))]
            faces=[list(map(int,s.split())) for s in islice(stream,int(next(stream)))]
            used={vertices[i] for f in faces for i in f}
            if tag=='E':
                edge=tuple(sorted(cc[vef(x)] for x in coords))
                assert edge not in edges
                assert used=={from_eighths(row[3]) for row in rods[edge]['worldRows']}
                edges.add(edge);total+=len(used)
            else:
                assert tag=='V' and used==connectors
                vertex=cc[vef(coords[0])];assert vertex not in origins;origins.add(vertex)
    assert origins==set(range(57)) and edges==set(rods) and total==2502
    out=dict(native_model=native.name,native_sha256=digest(native),raw_mesh_dump_sha256=digest(args.native_mesh_dump),
             lean_input='lean/data/solid-phi4.json',lean_input_sha256=digest(input_file),native_strut_convex_hull_input_vertex_sets_matched=len(edges),
             total_distinct_face_used_rod_vertices_summed_per_rod=total,native_connector_vertex_sets_and_origins_matched=len(origins),
             face_used_vertices_per_connector=len(connectors))
    (HERE/'Perkel-57-lean-input.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
