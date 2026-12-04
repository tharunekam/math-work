"""Pack a complete weighted half DAG for constant-offset Lean kernel lookup."""
from pathlib import Path
import hashlib,json,sys,zlib
from budget_witness import read

def main():
    inp,dest=map(Path,sys.argv[1:])
    h,B,nodes,_,front=read(zlib.decompress(inp.read_bytes()))
    w=(len(nodes)-1).bit_length();rows=[]
    for row in nodes:
        v=sum((n<<(w*j)) for j,n in enumerate(row or (0,0,0,0)))
        rows.append(v)
    chunks=[]
    for j in range(0,len(rows),32):
        t=sum(n<<(4*w*i) for i,n in enumerate(rows[j:j+32]));chunks.append(hex(t))
    groups=[chunks[i:i+16] for i in range(0,len(chunks),16)]
    name=f'WCF{h}B{B}';ns='CapDP.Packed.'+name
    rootData=['#['+', '.join(map(str,row))+']' for row in front]
    out=['import WeightedLayout','', 'namespace '+ns,'open CapDP.SymbolicImage','']
    for j,group in enumerate(groups):
        out+=['private def block'+str(j)+' : Array Nat := #[','  '+',\n  '.join(group)+']','']
    out+=['private def blocks : Array (Array Nat) := #[','  '+', '.join('block'+str(i) for i in range(len(groups)))+']','',
          'def child : Children','  | 0, _ => 0','  | n+1, d =>','    let idx := n+1',
          '    let chunk := (blocks[idx / 512]!)[(idx / 32) % 16]!',
          f'    (chunk >>> ({4*w}*(idx%32)+{w}*d.val)) &&& {2**w-1}','',
          'def roots : Array (Array Nat) := #[','  '+',\n  '.join(rootData)+']','',
          'def root (col used : Nat) : Nat := (roots[col]!)[used]!','',
          'theorem dead (d : PairDigit) : child 0 d=0 := rfl','', 'end '+ns,'']
    module=name+'Data'
    p=dest/(module+'.lean');p.write_text('\n'.join(out))
    ss=['import '+module,'import WeightedSeam','','namespace '+ns+'.Seam',
        'open CapDP.SymbolicImage CapDP.WeightedSeam CapDP.GeometryTransfer CapDP.PhysicalImage','',
        f'theorem check : excluded child (seamLayout {h}) (root 16 2) (root 15 2) 0 = true := by',
        '  decide +kernel','',
        f'theorem physical (w e : Boundary) (lo : Disjoint w.now e.next) (hi : Disjoint w.next e.now)',
        f'    (west : Reads child (root 16 2) (stateWord {h} w))',
        f'    (east : Reads child (root 15 2) (stateWord {h} e))',
        f'    (zero : vacancies {h} w e = 0) : False := by',
        f'  apply actual_excludes {h} w e lo hi child dead (root 16 2) (root 15 2) west east',
        '  rw [zero]','  exact check','','end '+ns+'.Seam','']
    q=dest/(name+'Seam.lean');q.write_text('\n'.join(ss))
    # Actual freeze of all weighted column checks, independently split by completed column.
    # Modulo names let a prover audit one stage under a single 30-minute limit.
    modules=[]
    for col in range(16):
        blockname=f'C{col:02d}'
        c=['import '+module,'','namespace '+ns+'.'+blockname,
           'open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical','']
        decls=[]
        for used in range(B+1):
            for delta in range(B+1-used):
                theorem=f'b{used}d{delta}'
                c += [f'theorem {theorem} : direct child (freeLayout {h})',
                      f'    ⟨root {col} {used},root {col+1} {used+delta},0⟩ {delta}=true := by decide +kernel','']
                decls.append(ns+'.'+blockname+'.'+theorem)
        c+=['end '+ns+'.'+blockname,'']
        target=dest/(name+blockname+'.lean');target.write_text('\n'.join(c))
        modules.append([target.name,decls])
    rec=dict(height=h,budget=B,maximum_id=len(nodes)-1,field_bits=w,rows=len(rows),chunks=len(chunks),
             data_bytes=p.stat().st_size,data_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
             seam_module=q.name,seam_source_sha256=hashlib.sha256(q.read_bytes()).hexdigest(),column_modules=modules)
    (dest/(name+'-manifest.json')).write_text(json.dumps(rec,indent=2)+'\n');print(name,p.stat().st_size,len(modules))
if __name__=='__main__':main()
