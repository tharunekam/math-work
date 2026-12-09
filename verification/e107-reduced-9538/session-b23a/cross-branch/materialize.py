"""Materialize the research assembly from immutable Git blobs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import urllib.parse

PACKAGE = Path(__file__).resolve().parent
V6 = {
    'repository':'tharunekam/math-work', 'head':'4bad743801321f5359f9486352567862126fe4e4',
    'path':'verification/e107-reduced-9538/final-candidate/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean',
    'bytes':512665, 'git_blob':'c9d12311698561220a7a5b603fd4a07b77350d93',
    'sha256':'aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222',
}
REGISTERED = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2'
def source(record, cached):
    if cached:
        data=cached.read_bytes()
    else:
        url = 'https://raw.githubusercontent.com/{repository}/{head}/'.format(**record) + urllib.parse.quote(record['path'])
        with tempfile.TemporaryDirectory() as temp:
            f=Path(temp)/'proof.lean'
            subprocess.run(['curl','--fail','--silent','--show-error','--location','--retry','4','--max-time','120',url,'-o',str(f)],check=True)
            data=f.read_bytes()
    git=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if (len(data),git,hashlib.sha256(data).hexdigest()) != (record['bytes'],record['git_blob'],record['sha256']):
        raise ValueError(f"Source mismatch for {record['path']}")
    return data.decode('utf-8')

def regular(case, src):
    region=case.lower().replace('.','_')
    name='Region'+case.replace('.','')
    ns=re.search(r'^namespace (\S+)',src,re.M)[1]
    sig=src.index('theorem core_false')
    end=src.index('\nend '+ns,sig)
    # Retain the author's original comments, data and mathematical proof.
    body=re.sub(r'(?m)^import [^\n]+\n', '', src[:end]).lstrip('\n')
    expl='(g : Table)' in src[sig:src.index(':= by',sig)]
    addition=f'''
theorem _root_.E107.Mixed.close_{region} : E107.Mixed.Closes .{region} := by
  intro h L anchors
  exact core_false {'h ' if expl else ''}(E107.Mixed.packet L) (E107.Mixed.noMono5 L)
    (E107.Mixed.noMono6 L) (E107.Mixed.noJoined44 L) (E107.Mixed.noJoined53 L) anchors
end {ns}
'''
    return name,'import MixedQuartetTransfer\n\n'+body+addition

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--cache',type=Path,help='directory containing the 16 originals named by their case IDs plus V6.lean')
    args=parser.parse_args()
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    records=json.loads((PACKAGE/'sources.json').read_text())['leaves']
    if len(records)!=16 or len({r['id'] for r in records})!=16:
        raise ValueError('Expected sixteen distinct source leaves')
    v6=source(V6,args.cache/'V6.lean' if args.cache else None)
    bridge_end='end OMA.E107ReachBridge'
    (out/'MixedGeometry.lean').write_text(v6[:v6.index(bridge_end)+len(bridge_end)]+'\n')
    shutil.copyfile(PACKAGE/'MixedQuartetTransfer.lean',out/'MixedQuartetTransfer.lean')
    def obtain(r):
        return r,source(r,args.cache/(r['id']+'.lean') if args.cache else None)
    modules=[]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for record,src in pool.map(obtain,records):
            case=record['id']
            if case in {'H4.R1.H1','H4.R1.H4'}:
                spec=importlib.util.spec_from_file_location('mixed_dzako',PACKAGE/'dzako.py')
                if spec is None or spec.loader is None:
                    raise RuntimeError('Missing Dzako case adapter')
                adapter=importlib.util.module_from_spec(spec)
                spec.loader.exec_module(adapter)
                files=adapter.generate(case,src)
                for name,body in files.items(): (out/(name+'.lean')).write_text(body)
                name='Region'+case.replace('.','')
            else:
                name,body=regular(case,src)
                (out/(name+'.lean')).write_text(body)
            modules.append((name,case.lower().replace('.','_')))
    assemble=''.join(f'import {mod}\n' for mod,_ in modules)
    assemble+=f'\n/-! Assembly of the sixteen independently attributed mixed-quartet regions. -/\n'
    assemble+=f'theorem OMA.solution : {REGISTERED} := by\n  apply OMA.E107ReachBridge.target_of_unsat\n  exact E107.Mixed.impossible_of_regions (by\n    intro r\n    cases r with\n'
    assemble+=''.join(f'    | {region} => exact E107.Mixed.close_{region}\n' for _,region in modules)
    (out/'Aggregate.lean').write_text(assemble.rstrip() + ')\n')
    files={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(out.glob('*.lean'))}
    (out/'inputs.json').write_text(json.dumps({'registered':REGISTERED,'source_files':files},indent=2)+'\n')

if __name__=='__main__':
    main()
