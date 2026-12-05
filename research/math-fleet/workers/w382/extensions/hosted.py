"""Check all one-point obstructions and both sharp contiguous prefix fibers in stock Lean."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,audit,imports,kernel
from render import generate,join
sys.path.insert(0,str(HERE.parent/"affine"))
from sharp import generate as sharp

def main(prior,build):
    build.mkdir(exist_ok=True,parents=True)
    lean=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
    assert COMPILER in lean
    done=set()
    def prep(name):
        if name in done or name=="Std":return
        output=build/(name+".lean")
        if name in BASE:
            path,expected=BASE[name];src=(prior/path).read_bytes()
            assert sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()==expected
            if name=="AffineCover":
                term=b"cases e : s i <;> by_cases f : i \xe2\x88\x88 points r <;> simp [coefficient, e, f]"
                assert src.count(term)==1
                src=src.replace(term,term.replace(b"coefficient, e, f",b"coefficient, f"))
            output.write_bytes(src)
        else:
            candidates=[p/(name+".lean") for p in (HERE,HERE.parent/"lean",HERE.parent/"halves")]
            paths=[p for p in candidates if p.is_file()];assert len(paths)==1,name
            shutil.copyfile(paths[0],output)
        for dep in imports(output):prep(dep)
        kernel(build,name);done.add(name)
    for name in ("DigitCover","AdjacentBank","ContiguousReduction"):prep(name)
    cases=json.loads((HERE.parent/"affine/contiguous-extrema.json").read_bytes())
    sharp_names,sharp_result=sharp(cases,build)
    expected=json.loads((HERE.parent/"affine/contiguous-audit.json").read_bytes())
    assert sharp_result==expected['fibers'] and sharp_names==expected['modules']
    for name in sharp_names:kernel(build,name)
    witness=(HERE/"extension-witnesses.jsonl.gz").read_bytes()
    import gzip
    report=json.loads((HERE/"extension-audit.json").read_bytes())
    assert sha256(gzip.decompress(witness)).hexdigest()==report['certificate_sha256']
    groups,masks=generate(witness,build)
    assert sha256(("\n".join(map(str,masks))+"\n").encode()).hexdigest()==report['source_catalogue_sha256']
    with ThreadPoolExecutor(2) as pool:list(pool.map(lambda name:kernel(build,name),groups))
    lanes=[]
    for i in range(0,len(groups),12):
        lane=f"ExtensionLane{i//12:02}";join(groups[i:i+12],lane,build);kernel(build,lane);lanes.append(lane)
    root="ExtensionCatalogue";join(lanes,root,build,masks);kernel(build,root)
    quals=[(root,"Erdos142Interval90.ExtensionClosure.ExtensionCatalogue.closed"),
           ("ContiguousSharp","Erdos142Interval90.AdjacentHalves.ContiguousSharp.exact0"),
           ("ContiguousSharp","Erdos142Interval90.AdjacentHalves.ContiguousSharp.exact1"),
           ("ContiguousReduction","Erdos142Interval90.ContiguousReduction.prefix_of_large"),
           ("ContiguousReduction","Erdos142Interval90.ContiguousReduction.both_halves_and_upper")]
    result=dict(compiler=lean,worker=os.environ['GITHUB_SHA'],prior="ea256c557a19175ef7970286c71faa34f7479641",
                original_geometry=report,sharp_prefixes=sharp_result,extension_groups=len(groups),
                axioms=audit(build,"AuditExtension",quals),exit_code=0,
                sources={p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob('*.lean'))})
    (build/'checker-result.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main(*(Path(s).resolve() for s in sys.argv[1:]))
