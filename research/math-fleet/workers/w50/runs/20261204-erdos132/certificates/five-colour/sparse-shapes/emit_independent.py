import itertools,json,sys
from pathlib import Path

def build(data,out,n):
    max_edges=3 if n==9 else 6
    rows=[]
    for ln in data.read_text().splitlines():
        k,*edges=map(int,ln.split())
        if k>max_edges:continue
        pairs=[divmod(e,10) for e in edges]
        word=sum(1<<(n*i+j) for i,j in pairs)
        def free(mask):return all(not (mask>>i&1 and mask>>j&1) for i,j in pairs)
        scopes=[mask for mask in range(1,1<<n) if free(mask) and all((mask>>j)&1 or not free(mask|(1<<j)) for j in range(n))]
        assert all(any((m>>a)&1 and (m>>b)&1 for m in scopes) for a,b in itertools.combinations(range(n),2) if (a,b) not in pairs)
        assert all(4<=m.bit_count()<=9 for m in scopes)
        rows.append((word,scopes))
    expected=28 if n==9 else 727
    assert sum(len(s) for _,s in rows)==expected
    namespace='Erdos132.SparseMarkedAtlas.Independent.N'+str(n)
    output=[]
    for chunk in range(0,len(rows),8):
        name=f'SparseIndependent{n}Page{chunk//8}';part=rows[chunk:chunk+8];output.append(name)
        s=['module','public import SparseIndependentAtlas','public section','namespace '+namespace,
           'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
           f'@[expose] def rows{chunk//8} : List Row := [',
           ',\n'.join('  ⟨'+str(w)+',['+','.join(map(str,m))+']⟩' for w,m in part)+']',
           f'theorem checked{chunk//8} : rows{chunk//8}.all (okay {n}) = true := by decide +kernel',
           'end '+namespace,f'#print axioms {namespace}.checked{chunk//8}','']
        (out/(name+'.lean')).write_text('\n'.join(s))
    aggregate='SparseIndependent'+str(n)+'All';pages=list(range(len(output)))
    s=['module']+['public import '+k for k in output]+['public section','namespace '+namespace,'set_option maxRecDepth 100000',
       '@[expose] def rows : List Row := '+' ++ '.join('rows'+str(k) for k in pages),
       f'theorem checked : rows.all (okay {n})=true := by simp only [rows,List.all_append,'+', '.join('checked'+str(k) for k in pages)+',Bool.and_self]',
       f'theorem scope_count : (rows.map (fun r => r.scopes.length)).sum={expected} := by decide +kernel',
       f'theorem all_free {{r : Row}} (mem : r∈rows) {{s : Nat}} (inside : s∈r.scopes) : Free (n:={n}) r.word s :=',
       '  free_of_okay (List.all_eq_true.mp checked r mem) inside',
       f'theorem every_edge {{r : Row}} (mem : r∈rows) (i j : Fin {n}) (ne : i≠j) (unmarked : unpack r.word i j=false) :',
       '    ∃ s∈r.scopes, s.testBit i.val=true ∧ s.testBit j.val=true :=',
       '  covering_of_okay (List.all_eq_true.mp checked r mem) i j ne unmarked',
       'end '+namespace,'#print axioms '+namespace+'.scope_count','#print axioms '+namespace+'.all_free','#print axioms '+namespace+'.every_edge','']
    (out/(aggregate+'.lean')).write_text('\n'.join(s));output.append(aggregate)
    (out/f'independent{n}.json').write_text(json.dumps({'order':output,'n':n,'scope_count':expected})+'\n')
if __name__=='__main__':
    build(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
