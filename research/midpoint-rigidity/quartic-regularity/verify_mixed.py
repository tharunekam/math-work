"""Integer contractions and exact rank witnesses for orthogonal mixed-plane cubics."""
from itertools import product, combinations_with_replacement, permutations
from collections import defaultdict
import json
from pathlib import Path
from quartic_symbol import determinant
def block(p,s):
    dims=[2]*p+[1]*s
    ax=[]
    tri=defaultdict(list)
    for g,dim in enumerate(dims):
       i=len(ax)
       ax.extend([g]*dim)
       tr=(i,i+1,i+1) if dim==2 else (i,i,i)
       for a,b,c in set(permutations(tr)):tri[a].append((b,c))
    labels=range(len(ax));gr=set(range(len(dims)))
    def cover(ids):return {ax[i] for i in ids}==gr
    rows=[(r,h) for r in labels for h in combinations_with_replacement(labels,4) if cover((r,*h))]
    cols=[(l,h) for l in labels for h in combinations_with_replacement(labels,3) if cover((l,*h))]
    rid={k:i for i,k in enumerate(rows)}
    A=[[0]*len(cols) for _ in rows]
    for c,(a,triple) in enumerate(cols):
       for b,k,m in set(permutations(triple)):
          for r,i in tri[m]:A[rid[r,tuple(sorted((a,b,k,i)))]][c]+=2
          for u,v in tri[a]:A[rid[m,tuple(sorted((u,v,b,k)))]][c]+=5
          for u,v in tri[k]:A[rid[m,tuple(sorted((a,b,u,v)))]][c]-=4
    return rows,cols,A

def main():
    rows = json.loads(Path(__file__).with_name('mixed-minors.json').read_text())
    for item in rows:
        p,s = item['mixed_planes'],item['scalar_axes']
        row_index,columns,A = block(p,s)
        assert len(columns)==item['columns'] and len(row_index)==item['rows']
        I,J = item['row_indices'],item['column_indices']
        expected = len(columns) - int((p,s)==(1,0))
        assert len(set(I))==len(I)==len(set(J))==len(J)==expected
        minor = [[A[i][j] for j in J] for i in I]
        assert determinant(minor)==item['determinant']!=0
        if (p,s)==(1,0):
            j=(-2,0,-4,0,0,-1,0,8)
            assert all(not sum(x*y for x,y in zip(row,j)) for row in A)
    print(json.dumps([dict(mixed_planes=item['mixed_planes'],
                           scalar_axes=item['scalar_axes'],
                           columns=item['columns'],
                           kernel_dimension=item['columns']-len(item['column_indices']))
                      for item in rows],indent=2))

if __name__=='__main__':
    main()
