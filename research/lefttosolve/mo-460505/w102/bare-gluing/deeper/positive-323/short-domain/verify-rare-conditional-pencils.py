"""Replay a two-template D1297 pencil mask in both complete signed vector planes."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import subprocess

HERE=Path(__file__).resolve().parent
def check(condition,what):
    if not condition:raise ValueError(what)
def digest(x):return sha256(x).hexdigest()
def read(p):return json.loads(p.read_bytes())
def work(directory, requested):
    directory.mkdir(exist_ok=True,parents=True)
    subprocess.run(['node',str(HERE/'reconstruct-1996-incidence-input.mjs'),str(directory)],check=True)
    binary=directory/'project-conditional'
    subprocess.run(['g++','-O2','-std=c++17',str(HERE/'project-1996-conditional-pencils.cpp'),'-o',str(binary)],check=True)
    rare=read(HERE/'vector-1297-rare-models.json')
    for t in requested:
        doc=read(HERE/f'vector-1297-{t}-shared-pencil-mask.json')
        check(doc['condition']==[1297,t],'wrong hypothesis')
        tables=[row for row in rare if row['t']==t]
        check(len(tables)==2 and {row['template'] for row in tables}=={row['model'] for row in doc['models']},'conditional alternatives')
        total=None
        for rec in doc['models']:
            model=next(row for row in tables if row['template']==rec['model']);T=model['table']
            check(T==rec['active_table'] and len(T)==13,'certified signed vector table')
            path=directory/'template.tsv';path.write_text(''.join(f'{d} {s}\n' for d,s in T))
            primary=[binary,directory/'geometry.bin',directory/'labels.bin',directory/'flags.bin',directory/'raw-mask-baseline.bin',directory,path]
            stats=json.loads(subprocess.run(primary,check=True,capture_output=True,text=True).stdout)
            check(stats['line_pencils']==43 and stats['conditional_equivalences']==rec['conditional_equivalences'],'pencil equivalences')
            check([stats[k] for k in ['old_positive','model_positive','old_exterior','model_exterior','new_long_families','new_short_labels']]==rec['counts'],'geometric and signed counts')
            flags=(directory/'model-conditional-projected-flags.bin').read_bytes();check(digest(flags)==rec['physical_flags_sha256'],'individual signed-model incidences')
            mask=(directory/'model-conditional-forbidden-sums.bin').read_bytes();check(digest(mask)==rec['model_mask_sha256'],'individual signed-model mask')
            total=mask if total is None else bytes(x&y for x,y in zip(total,mask))
        check(digest(total)==doc['bitmask_sha256'] and total==decompress(b64decode(doc['bitmask_zlib_base64'],validate=True)),'alternative-independent signed mask')
        check(sum(b.bit_count() for b in total)==doc['conditional_cells'],'conditional cardinality')
        print(json.dumps({'D1297':t,'templates':2,'common_conditional_cells':doc['conditional_cells'],'sha256':digest(total)}),flush=True)
def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('t',type=int,choices=[33,46,57,65,942,1834],nargs='+')
    p.add_argument('--work',type=Path);a=p.parse_args()
    if a.work:work(a.work,a.t)
    else:
        with TemporaryDirectory(prefix='w102-rare-pencils-') as d:work(Path(d),a.t)
if __name__=='__main__':main()
