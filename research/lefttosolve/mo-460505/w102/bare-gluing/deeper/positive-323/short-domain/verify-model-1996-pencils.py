"""Replay the conditional 43-pencil projection for the unique vector host at D(1297)=1996."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import subprocess

HERE=Path(__file__).resolve().parent
def digest(data):return sha256(data).hexdigest()
def require(test, message):
    if not test:raise ValueError(message)

def verify(work, full_mask):
    work.mkdir(exist_ok=True,parents=True)
    report=json.loads((HERE/'model-1996-conditional-pencils.json').read_bytes())
    expected=decompress(b64decode(report['bitmask_zlib_base64'],validate=True))
    require(digest(expected)==report['bitmask_sha256'],'archived mask')
    subprocess.run(['node',str(HERE/'reconstruct-1996-incidence-input.mjs'),str(work)],check=True)
    exe=work/'project-1996'
    subprocess.run(['g++','-O2','-std=c++17',str(HERE/'project-1996-conditional-pencils.cpp'),'-o',str(exe)],check=True)
    cmd=[str(exe),str(work/'geometry.bin'),str(work/'labels.bin'),str(work/'flags.bin'),str(work/'raw-mask-baseline.bin'),str(work)]
    proc=subprocess.run(cmd,capture_output=True,text=True,check=True)
    stats=json.loads(proc.stdout)
    require(stats['line_pencils']==43 and stats['conditional_equivalences']==report['merged_conditional_incidence_classes'],'pencil count')
    names=['old_positive','model_positive','old_exterior','model_exterior','new_long_families','new_short_labels']
    require([stats[n] for n in names]==report['counts'],'positive and exterior statistics')
    require(stats['new_conditional_cells']==report['raw_signed_cells'],'signed-cell cardinality')
    actual=(work/'model-1996-forbidden-sums.bin').read_bytes()
    require(actual==expected,'raw signed projection')
    require(digest((work/'model-1996-projected-flags.bin').read_bytes())==report['statuses_sha256'],'every individual physical membership')
    result={'verified_individual_cells':stats['new_conditional_cells'],'sha256':digest(actual),'conditional_equivalences':stats['conditional_equivalences']}
    if full_mask:
        baseline=full_mask.read_bytes()
        require(len(baseline)==len(expected) and digest(baseline)=='938b7e2e487262c496341b3db827792b06f2451bf4bfe479db3022ae1d1be177','623222 global mask')
        result['globally_live_conditional_exclusions']=sum((x & ~y).bit_count() for x,y in zip(actual,baseline))
    print(json.dumps(result))

def main():
    ap=ArgumentParser(description=__doc__);ap.add_argument('--work',type=Path)
    ap.add_argument('--global-623222',type=Path,help='Optional full global bitmap for the overlap count')
    a=ap.parse_args()
    if a.work:verify(a.work,a.global_623222)
    else:
        with TemporaryDirectory(prefix='w102-model-1996-') as work:verify(Path(work),a.global_623222)
if __name__=='__main__':main()
