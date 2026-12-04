"""Independent explicit graph validator and exhaustive diagonal-completion tester."""
from pathlib import Path
import hashlib
import itertools
import json
import sys

def validate(matrix):
    q=len(matrix)
    assert all(matrix[i][j]==matrix[j][i] for i in range(q) for j in range(q))
    vertices=list(itertools.product(range(q),repeat=2))
    neighbors={(i,x):{(j,(matrix[i][j]-x)%q) for j in range(q) if j!=i}
               for i,x in vertices}
    max_codegree=max(len(neighbors[a]&neighbors[b])
                    for a,b in itertools.combinations(vertices,2))
    assert max_codegree<=1
    assert all(len(ns)==q-1 for ns in neighbors.values())
    triangles=sum(1 for a,b,c in itertools.combinations(vertices,3)
                  if b in neighbors[a] and c in neighbors[a] and c in neighbors[b])
    row_sums=[sum(x for x in row if x is not None)%q for row in matrix]
    group_sum=sum(range(q))%q
    completions=[]
    for constant in range(q):
        diagonal=[(constant-r)%q for r in row_sums]
        complete=lambda i,j: diagonal[i] if i==j else matrix[i][j]
        if all(len({(complete(i,k)-complete(j,k))%q for k in range(q)})==q
               for i,j in itertools.combinations(range(q),2)):
            completions.append({'constant':constant,'diagonal':diagonal})
    # Nonzero group sum independently precludes a full diagonal completion.
    if group_sum:
        assert not completions
    return {'q':q,'vertices':q*q,'edges':q*q*(q-1)//2,
            'degree':q-1,'max_codegree_distinct':max_codegree,'triangles':triangles,
            'row_sums':row_sums,'total_group_sum':group_sum,
            'full_reflection_diagonal_completions':completions}

if __name__=='__main__':
    source=Path(__file__)
    reports=[]
    inputs=[]
    for filename in sys.argv[1:]:
        payload=Path(filename).read_bytes()
        inputs.append({'file':str(filename),'sha256':hashlib.sha256(payload).hexdigest()})
        data=json.loads(payload)
        entries=data.get('results',[data])
        for entry in entries:
            if entry.get('found'):
                reports.append({'input':str(filename),**validate(entry['matrix'])})
    out={'validator_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'lean_verified':False,'validation':'explicit adjacency, all vertex-pair codegrees, all diagonal constants',
         'inputs':inputs,
         'checks':reports}
    (source.parent/'cover_reflections_validation_current.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))
