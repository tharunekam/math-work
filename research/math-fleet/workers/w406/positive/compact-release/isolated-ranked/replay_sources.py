"""Reproduce the registered PLift source and its two private optimization variants from the worker tree."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
release=here.parent
cache=here/'residual-cache'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,help='keep a copy of the combined candidate after validation')
args=parser.parse_args()
def only_source(directory):
    paths=list((directory/'proofs').glob('*.lean'))
    if len(paths)!=1:raise ValueError(f'Expected one proof under {directory}, found {len(paths)}')
    return paths[0]
def copy(source,dest):
    dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
with tempfile.TemporaryDirectory() as tmp:
    top=Path(tmp);work=top/'full-lifted';work.mkdir()
    originals=release/'predict-cutoffs'
    for src,dst in [
        (only_source(release/'deferred-checkpoints'),'CurrentRanked.lean'),
        (only_source(originals/'lifted-decisions'),'PriorLifted.lean'),
        (here/'isolate.py','isolate.py'),(cache/'cache_chunks.py','cache_chunks.py'),
        (here/'verification/compare_codecs.py','compare_codecs.py'),
        (cache/'combine_threshold.py','combine_threshold.py')]:
        copy(src,work/dst)
    copy(only_source(originals/'terminal-threshold'),top/'abstract-product/candidate.lean')
    for script in ['isolate.py','compare_codecs.py','cache_chunks.py','combine_threshold.py']:
        subprocess.run([sys.executable,str(work/script)],check=True)
    if (work/'Isolated.lean').read_bytes()!=only_source(here).read_bytes():
        raise ValueError('Regenerated PLift source differs from the registered file')
    final=work/'ElidedCachedIsolated.lean'
    digest=hashlib.sha256(final.read_bytes()).hexdigest()
    if digest!='5795a3adb48832a87daaa1c6e5159281ccf73c292e159bbbef622116fe2f6dc8':
        raise ValueError('Combined source digest differs')
    if args.output:copy(final,args.output)
    print('Reproduced original registered source and all candidate checkpoint boundaries.')

