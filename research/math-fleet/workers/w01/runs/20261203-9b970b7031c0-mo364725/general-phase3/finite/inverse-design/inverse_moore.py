"""Test a prescribed missing-triangle family which obstructs every single cone basis."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

import numpy as np
from verify_example import determinant
from intersection import intersection


def run(source):
    data=json.loads(source.read_text())
    assert data['absolute_maximal_minor_histogram']=={'2':27,'3':18,'6':6}
    named=sorted({v for t in data['triangles_oriented'] for v in t})
    ids={v:i for i,v in enumerate(named)}
    prescribed={tuple(sorted(ids[v] for v in t)) for t in data['triangles_oriented']}
    m=len(named);V=range(m)
    edges={e for t in prescribed for e in combinations(t,2)}
    triples=list(combinations(V,3));four=list(combinations(V,4))
    all_edges=set(combinations(V,2));edges_added=[]
    while edges!=all_edges:
        for t in triples:
            new=set(combinations(t,2))-edges
            if len(new)==1:
                e=new.pop();edges.add(e);prescribed.add(t);edges_added.append((e,t))
                break
        else:raise AssertionError('failed edge expansion')
    missing=set(triples)-prescribed
    # First give the inverse design its strongest feasible closed test. Adding the
    # last missing triangle in a tetra is an elementary pair; the residual matrix
    # then supplies a completion determinant for the original one by identity pivots.
    fill=[]
    while True:
        found=False
        for t in four:
            left=[s for s in combinations(t,3) if s in missing]
            if len(left)==1:
                f=left[0];missing.remove(f);fill.append((t,f));found=True
        if not found:break
    if not missing:
        return {'m':m,'expanded_graph_pairs':edges_added,'prescribed_triangles_before_free_pairs':sorted(prescribed),
                'tetrahedron_triangle_pivots':fill,'remaining_missing':0,'full_relative_absolute_determinant':1,
                'source_sha256':sha256(source.read_bytes()).hexdigest()}
    # Compress the signed matrix after prescribing cone columns on non-apex missing
    # triangles. Its reduced rows are the missing triangles containing the apex.
    apex=0
    id4={f:j for j,f in enumerate(four)}
    def sign(row,col):
        v=next(i for i in col if i not in row)
        return (-1)**col.index(v)
    leaves=sorted(f for f in missing if apex not in f)
    root=sorted(f for f in missing if apex in f);row_id={t:i for i,t in enumerate(root)}
    reduced=np.zeros((len(root),len(four)),dtype=np.int16)
    cone_res={}
    for f in leaves:
        t=tuple(sorted((apex,*f)));pivot=sign(f,t)
        cone_res[f]=[(row_id[s],sign(s,t)*pivot) for s in combinations(t,3) if s in row_id]
    for j,t in enumerate(four):
        for s in combinations(t,3):
            cof=sign(s,t)
            if s in row_id:reduced[row_id[s],j]+=cof
            elif s in cone_res:
                for i,q in cone_res[s]:reduced[i,j]-=cof*q
    res=intersection(reduced)
    det=None if res['cut'] else determinant(reduced[:,res['basis']])
    return {'m':m,'source_sha256':sha256(source.read_bytes()).hexdigest(),'expanded_graph_pairs':edges_added,
            'prescribed_triangles_before_free_pairs':sorted(prescribed),'tetrahedron_triangle_pivots':fill,
            'remaining_missing':len(missing),'residual_missing_triangle_list':sorted(missing),
            'apex':apex,'cone_tetrahedron_pivots':[id4[tuple(sorted((apex,*f)))] for f in leaves],
            'residual_row_count':len(root),'remaining_columns_lexicographic':True,'residual_intersection':res,
            'absolute_full_relative_determinant':None if det is None else abs(det)}

if __name__=='__main__':
    import sys
    result=run(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if isinstance(v,(int,bool)) or v is None})
