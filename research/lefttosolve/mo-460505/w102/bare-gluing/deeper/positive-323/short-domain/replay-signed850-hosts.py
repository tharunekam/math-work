"""Rebuild the model-specific flags, the two incidence partitions and the D850 host census."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import os
import struct
import subprocess

HERE=Path(__file__).resolve().parent
N=2187

def add(x,y):
    return sum(k*((x//k+y//k)%3) for k in (1,3,9,27,81,243,729))

def read(path):
    return json.loads(path.read_bytes())

def digest(path):
    with path.open('rb') as source:
        return sha256(source.read()).hexdigest()

def run(data,work,source,expected,template_path=None,generator=None,cosets=None,mask_dir=None,existing_input=None):
    work.mkdir(parents=True,exist_ok=True)
    inputs=existing_input or work/'inputs'
    if existing_input is None:
        subprocess.run(['node',data/'reconstruct-1996-incidence-input.mjs',inputs],check=True)
    cpp=(data/'project-1996-conditional-pencils.cpp').read_text()
    guard='if(count!=43)throw runtime_error("uncovered line types");'
    if cpp.count(guard)!=1:raise ValueError('Unexpected source for the standard 43-pencil projector')
    # Keep the fixed template's vector plane. Only the count of known pencils changes.
    impl=work/'project45.cpp'
    impl.write_text(cpp.replace(guard,guard.replace('43','45')))
    exe=work/'project45'
    subprocess.run(['g++','-O2','-std=c++17',impl,'-o',exe],check=True)
    geometry=bytearray((inputs/'geometry.bin').read_bytes())
    for d,t in [(1322,0),(271,850),(1121,850),(1308,850)]:
        for a in [d,add(d,d)]:
            if struct.unpack_from('<h',geometry,2*a)[0] not in (-1,t):
                raise ValueError('Conflicting original line')
            struct.pack_into('<h',geometry,2*a,t)
    geometric=work/'geometry45.bin';geometric.write_bytes(geometry)
    mask=work/'absolute-623903.bin'
    mask.write_bytes(decompress(b64decode(read(data/'absolute-signed-623903.json')['bitmask_zlib_base64'],validate=True)))
    if digest(mask)!='bdad80868953bcfc7ec45620d69a464c255069aeb0022831e524915c716c2101':raise ValueError('Absolute signed projection')
    alternatives=[m for m in read(data/'vector-1297-rare-models.json') if m['t']==1834]
    if sorted(m['template'] for m in alternatives)!=[1857,1861]:raise ValueError('Exhaustive parent alternatives')
    stage=dict(read(data/'signed1834-third-pencil-feedback.json')['models'])
    for model in alternatives:
        k=model['template'];table=work/f'{k}.tsv'
        table.write_text(''.join(f'{d} {t}\n' for d,t in model['table']))
        group_file=work/f'groups45-{k}.bin'
        env=dict(os.environ,W102_CONDITIONAL_GROUPS_PATH=str(group_file.resolve()))
        subprocess.run([exe,geometric,inputs/'labels.bin',inputs/'flags.bin',mask,work,table],check=True,env=env)
        flags=work/f'signed1834-{k}-45-flags.bin'
        (work/'model-conditional-projected-flags.bin').replace(flags)
        if digest(flags)!=stage[k]['flags'] or digest(work/'model-conditional-forbidden-sums.bin')!=stage[k]['mask']:raise ValueError('Primitive conditional projection')
    generator=generator or data.parent/'nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs'
    cosets=cosets or data/'vector-coset-equivalences.mjs'
    result=work/'replayed-signed850-hosts.json'
    env=dict(os.environ)
    if template_path:env['W102_CANONICAL_TEMPLATE_BANK']=str(template_path)
    subprocess.run(['node','--max-semi-space-size=2',source,inputs/'labels.bin',result,data,generator,mask_dir or data,cosets,work,work],env=env,check=True)
    def canonical(obj):
        if isinstance(obj,list):return [canonical(x) for x in obj]
        if not isinstance(obj,dict):return obj
        normalized={k:canonical(v) for k,v in obj.items() if k!='bitmask_zlib_base64'}
        if 'bitmask_zlib_base64' in obj:
            content=decompress(b64decode(obj['bitmask_zlib_base64'],validate=True))
            if len(content)!=597872 or sha256(content).hexdigest()!=obj['bitmask_sha256']:
                raise ValueError('Invalid decompressed signed-cell bitmap')
        return normalized
    if expected is not None and canonical(read(result))!=canonical(read(expected)):
        raise ValueError('Full surviving tables or conditional projection differ')
    r=read(result)['nonnative_and_native_projection']
    print(json.dumps({'signed_tables':[m['remaining_tables'] for m in read(result)['models']],'hole_850_totals':r['distinct_surviving_totals_D850'],'new_conditional_cells':r['common_delta']['cells'],'raw_delta_sha256':r['common_delta']['bitmask_sha256']}))

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('--data',type=Path,default=HERE);p.add_argument('--source',type=Path,default=HERE/'census-signed850-hosts.mjs');p.add_argument('--expected',type=Path,default=HERE/'signed850-hosts.json');p.add_argument('--work',type=Path);p.add_argument('--canonical-template-bank',type=Path);p.add_argument('--generator',type=Path);p.add_argument('--coset-module',type=Path);p.add_argument('--mask-dir',type=Path);p.add_argument('--existing-inputs',type=Path);a=p.parse_args()
    def go(work):
        run(a.data,work,a.source,a.expected,a.canonical_template_bank,a.generator,a.coset_module,a.mask_dir,a.existing_inputs)
    if a.work:go(a.work)
    else:
        with TemporaryDirectory(prefix='w102-signed850-') as tmp:go(Path(tmp))
