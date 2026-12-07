"""Split exact dual coefficient addition into kernel-checked state transitions."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path

def emit(source,model_dir,out):
    sys.path.insert(0,str(Path(model_dir).resolve()))
    from exact import IntegerModel
    raw=Path(source).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='630f14a887d2aa5464d53614ba91c64413d64bd6f1b39f088bbdf35b9cba3a3b'
    b=json.loads(gzip.decompress(raw))
    m=IntegerModel(53,[0,1],[],b['five'],b['tables'])
    codes=[None]*len(m.bounds)
    for a in range(329):codes[a]=a
    for s,ps in enumerate(m.sites):
        for j,r in ps:codes[j]=329+8*s+r
    for h in range(1,329):codes[m.d[h]]=5585+h;codes[m.e[h]]=5914+h
    q=b['denominator'];arr=[0]*8192
    for j,c in enumerate(m.objective):arr[codes[j]]=q*c
    order=[int(f'{i:013b}'[::-1],2) for i in range(8192)]
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    header='namespace Erdos28.Sparse53.Cert53\nset_option maxRecDepth 500000\nset_option maxHeartbeats 12000000\n'
    def snap(k,rhs):
        width=112
        words=[]
        for i in order:
            c=arr[i];v=2*c if c>=0 else -2*c-1
            assert 0<=v<2**width
            words.append(v)
        nodes=[]
        for start in range(0,len(words),32):
            packed=sum(v<<(width*j) for j,v in enumerate(words[start:start+32]))
            nodes.append('(Tree.zero 5)' if packed==0 else '(page 112 5 '+hex(packed)+')')
        while len(nodes)>1:nodes=['(.branch '+a+' '+c+')' for a,c in zip(nodes[::2],nodes[1::2])]
        rhs_text=str(rhs) if rhs>=0 else '('+str(rhs)+')'
        (out/f'DualSnapshot{k:02d}.lean').write_text('import PackedStates53\n'+header+f'def state{k:02d} : State := ⟨{nodes[0]}, {rhs_text}⟩\nend Erdos28.Sparse53.Cert53\n')
    sets=[];start=0;cost=0;rhs=0;snap(0,0)
    def finish(end):
        k=len(sets)
        snap(k+1,rhs);count=end-start
        sets.append((start,count))
        (out/f'DualStep{k:02d}.lean').write_text(f'import DualSnapshot{k:02d}\nimport DualSnapshot{k+1:02d}\n'+header+f'''
theorem step{k:02d} : run state{k:02d} ((batch {start} {count}).map (weighted tables)) = state{k+1:02d} := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step{k:02d}
''')
    for i,(tag,w) in enumerate(b['dual']):
        terms,r,_=m.row(tag)
        if i>start and cost+len(terms)>2000:
            finish(i);start=i;cost=0
        for j,c in terms:arr[codes[j]]-=w*c
        rhs+=w*r;cost+=len(terms)
    finish(len(b['dual']))
    assert rhs==-166404148376316561963975928283
    box=sum(min(arr[codes[j]]*l,arr[codes[j]]*h) for j,(l,h) in enumerate(m.bounds))
    assert box==-114104894902444616198194649541
    (out/'boundaries.json').write_text(json.dumps(sets)+'\n')
    (out/'DualInitial53.lean').write_text('import DualSnapshot00\n'+header+'''
theorem initialState : initial (10^26) objective = state00 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.initialState
''')
    k=len(sets)
    (out/'DualFinalBox53.lean').write_text(f'import DualSnapshot{k:02d}\n'+header+f'''
theorem packedBox : state{k:02d}.coeff.boxMin lo hi = -114104894902444616198194649541 := by decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.packedBox
''')
    print('segments',len(sets),'snapshots',len(sets)+1)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('model_dir');p.add_argument('output')
    v=p.parse_args();emit(v.source,v.model_dir,v.output)
