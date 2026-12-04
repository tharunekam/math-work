"""Build a single literal-occurrence index for the union of the four certified CNF selections."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
SAT = HERE.parent.parent/'sat'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*cmd):
    return subprocess.run(cmd,text=True,capture_output=True,check=True).stdout


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--cxx',default='g++')
    a=p.parse_args()
    bits=HERE.parent/'cores/CoreBitmaps.lean'
    bitsets=[]
    for body in re.findall(r':= #\[(.*?)\]',bits.read_text(),re.S):
        bitsets.append([int(q.strip(),16) for q in body.split(',')])
    assert len(bitsets)==4
    union=set()
    for masks in bitsets:
        union.update(i for i in range(35750) if (masks[i//256]>>(i%256))&1)
    records=[]
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        run(a.cxx,'-O3','-std=c++17',SAT/'verify_dpll.cpp','-o',t/'verify')
        previous=None
        for n in range(1,5):
            original=SAT/'canonical-cases'/f'h{n}.cnf'
            header,*lines=original.read_text().splitlines()
            assert header=='p cnf 1040 35750'
            rows=[list(map(int,x.split()[:-1])) for x in lines]
            seed=[i for i in sorted(union) if len(rows[i])<=1]
            hits=[[] for _ in range(2080)]
            for i in sorted(union):
                assert i<65536
                if len(rows[i])>1:
                    for v in rows[i]:hits[2*(abs(v)-1)+(v>0)].append(i)
            current=(seed,hits)
            assert previous is None or current==previous
            previous=current
            reduced=t/f'h{n}.cnf'
            reduced.write_text(f'p cnf 1040 {len(union)}\n'+'\n'.join(lines[i] for i in sorted(union))+'\n')
            tree=HERE.parent/'rotated'/(f'h{n}-long.tree' if n<4 else 'h4.tree')
            check=json.loads(run(t/'verify',reduced,tree)); assert check['independent_replay']=='PASS'
            records.append({'case':n,'cnf_sha256':digest(original),'union_cnf_sha256':digest(reduced),'tree_sha256':digest(tree),'verification':check})
        src='''namespace W40OccurrenceIndex

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 65536 :: unpack n (w / 65536)

private def decode (w : Nat) := unpack (w.log2 / 16) w

'''
        names=[]
        for i in range(0,len(hits),32):
            vals=[]
            for ids in hits[i:i+32]:
                if not ids:vals.append('[]');continue
                word=1
                for cid in reversed(ids):word=word*65536+cid
                vals.append('decode '+hex(word))
            name=f'p{i//32}'
            names.append(name)
            src+=f'private def {name} : Array (List Nat) := #['+',\n'.join(vals)+']\n'
        src+='private def pages := #['+','.join(names)+']\n'
        src+='def hits (i : Nat) : List Nat := ((pages[i/32]?).bind fun p => p[i%32]?).getD []\n'
        src+='def units : List Nat := ['+','.join(map(str,seed))+']\nend W40OccurrenceIndex\n'
        dst=HERE/'Index.lean';dst.write_text(src)
        harness=t/'Test.lean';out=t/'idx.bin'
        harness.write_text(src+'''
def main (args : List String) : IO Unit := do
  let mut b := ByteArray.empty
  for i in [0:2080] do
    for j in W40OccurrenceIndex.hits i do
      b := (b.push j.toUInt8).push (j/256).toUInt8
    b := (b.push 255).push 255
  IO.FS.writeBinFile (args.headD "idx.bin") b
''')
        start=monotonic()
        result=subprocess.run([a.lean,'-j1','--run',harness,out],check=True,text=True,capture_output=True)
        expected=b''.join(b''.join(j.to_bytes(2,'little') for j in ids)+b'\xff\xff' for ids in hits)
        assert out.read_bytes()==expected
        proof=t/'SortedPrefix.lean'
        probes=[0,64,1099,1847]
        tests=[]
        for i in probes:
            xs=','.join(map(str,hits[i]))
            tests.append(f'theorem hits{i} : W40OccurrenceIndex.hits {i} = [{xs}] := by decide +kernel\n#print axioms hits{i}')
        proof.write_text(src+'\n'+'\n'.join(tests)+'\n')
        kernel=subprocess.run([a.lean,'-j1',proof],check=True,text=True,capture_output=True)
        record={'index_sha256':digest(dst),'index_source_bytes':len(src.encode()),'union_clauses':len(union),
            'occurrences':sum(map(len,hits)),'unit_ids':seed,'original_core_bitmaps_sha256':digest(bits),
            'verifier_sha256':digest(SAT/'verify_dpll.cpp'),'lean_version':run(a.lean,'--version').strip(),
            'roundtrip_command':'lean -j1 --run Test.lean idx.bin','roundtrip_exit':result.returncode,
            'roundtrip_bytes':len(expected),'roundtrip_sha256':digest(out),'kernel_proof_sha256':digest(proof),
            'kernel_command':'lean -j1 SortedPrefix.lean','kernel_exit':kernel.returncode,
            'kernel_stdout':kernel.stdout,'kernel_stderr':kernel.stderr,'total_lean_seconds':round(monotonic()-start,3),'cases':records}
        (HERE/'index-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
        print(json.dumps(record,indent=2),flush=True)


if __name__=='__main__':main()
