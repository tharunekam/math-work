"""Generate and audit the complete C00 public submission subtree from either canonical certificate route."""
import argparse
import base64
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

PREFIX='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1'
PARENT=PREFIX+'.H1.R1'
TARGET=PARENT+'.H4'
BRIDGE_SHA='779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
PARENTS_SHA='aa943da65758e8809c2eec69b0c456d2730183b942e6d0c01c2086dade680a66'
TOOLS={'geo_tree.py':'f81df11b881d278d494124f7bf0cd0f6cfe7ee5dfcc166e2322123c9548d3fd8','geo_terminals.py':'e0465a839b5d2ef3467c0c9e283502549cda39d43174e99e179f3acab5b2cdfd','audit_physical.py':'97a5d3f5bc23ef91d5cb14e741afd5cd101cd79468edc2cfee92d20eef5fdf7c','pack_physical.py':'74b4617844ce6bb7edf89f4a2e550048532bb3aae989c198bcccab0367ef854e'}
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def require(value,why):
    if not value:raise ValueError(why)

def prepare(worker,tools,workspace):
    release=workspace/'vega113/release';release.mkdir(parents=True)
    for name,expected in TOOLS.items():
        source=tools/('c00_'+name)
        if not source.is_file():source=tools/name
        require(digest(source)==expected,'unexpected generator '+name);shutil.copyfile(source,release/name)
    packet=read(worker/'release/three-strata-verification.json')
    raw=base64.b64decode(packet['archive'],validate=True)
    require(sha(raw)==packet['sha256']==PARENTS_SHA,'upstream parent archive mismatch')
    parents=['reductions/'+PREFIX+'.lean','reductions/'+PARENT+'.lean']
    template='proofs/'+PARENT+'.H1.lean'
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r:xz') as t:
        for name in parents+[template]:
            m=t.getmember(name);require(m.isfile(),'unexpected parent archive member');data=t.extractfile(m).read()
            require(sha(data)==packet['files'][name],'parent source hash mismatch')
            if name in parents:
                (release/name).parent.mkdir(exist_ok=True);(release/name).write_bytes(data)
            else:
                code=data.decode();a=code.index('theorem pair0 (w :');b=code.index('\n\nprivate theorem',a)
                pairs=code[a:b]+'\n'
                require(re.findall(r'^theorem pair(\d) ',pairs,re.M)==list('01234'),'five parent pair-mass identities unavailable')
                (release/'pair-lemmas.lean').write_text(pairs)
    bridge=workspace/'vega113-analytic/bridge';bridge.mkdir(parents=True)
    b=lzma.decompress(base64.b64decode((worker/'bridge/H1Bridge.lean.xz.b64').read_bytes()))
    require(sha(b)==BRIDGE_SHA,'upstream H1 bridge changed');(bridge/'H1Bridge.lean').write_bytes(b)
    return release

def restore(archive,receipt,workspace):
    provenance=receipt['provenance'];canonical=receipt['canonicalization'];arith=receipt['literal_replay'];arity=receipt['proof_arity'];modules=receipt['modules']
    require(provenance.get('cell')==0 and provenance.get('whole_cell') is True and provenance.get('open_leaves',provenance.get('unresolved_paths'))==0,'a complete C00 provenance receipt is required')
    require(canonical.get('cell')==0 and canonical.get('whole_cell') and canonical.get('open_leaves')==0,'C00 canonicalization was incomplete')
    require(arity.get('theorem')=='W113Vega13.C00.solved' and arity.get('entry_module')=='H1Cell00','wrong source theorem or partial C00 family')
    want=canonical['lean_sha256'];require(want==arith['lean_sha256']==arity['monolithic_sha256'],'source receipts disagree')
    stats=arith['checked']['C00'];require(stats['leaves']==arity['source_leaf_proofs'] and stats['policies']==arity['arity_checked_policies'],'proof arity and literal checker differ')
    require(digest(archive)==modules['archive_sha256'],'C00 module archive hash mismatch')
    cell=workspace/'vega113-compute/hosted-cells/C00';src=cell/'modules';src.mkdir(parents=True)
    with tarfile.open(archive,mode='r:xz') as t:
        meta=t.getmember('manifest.json');require(meta.isfile(),'missing module manifest');mt=t.extractfile(meta).read();manifest=json.loads(mt)
        if 'manifest_sha256' in modules:require(sha(mt)==modules['manifest_sha256'],'module manifest hash mismatch')
        files=manifest['file_sha256']
        require(manifest['namespace']=='W113Vega13.C00' and manifest['entry']=='H1Cell00' and manifest['original_sha256']==want and manifest['leaves']==stats['leaves'],'archive is outside the registered full C00 domain')
        require(set(t.getnames())==set(files)|{'manifest.json'} and len(t.getnames())==len(files)+1,'unexpected archive members')
        for name,h in files.items():
            require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*\.lean',name),'invalid module name')
            f=t.getmember(name);require(f.isfile(),'expected a regular source');data=t.extractfile(f).read();require(sha(data)==h,'source module hash mismatch '+name);(src/name).write_bytes(data)
        (src/'manifest.json').write_bytes(mt)
    context=manifest['context'];require(context=='H1C00Contexts','unexpected C00 rooted context')
    filename=cell/'H1Cell00.lean'
    def body(data):
        m=re.search(rb'^namespace W113Vega13\.',data,re.M);require(m,'module namespace missing');return data[m.start():]
    with filename.open('wb') as out:
        full=(src/(context+'.lean')).read_bytes();out.write(full)
        require(re.search(rb'^def t0 := roots 0 true$',full,re.M),'partial or different physical root')
        for name,entry in manifest['modules'].items():
            b=(src/(name+'.lean')).read_bytes();require(b.startswith(('import '+context+'\n').encode()),'leaf module context mismatch')
            ids=[int(v) for v in re.findall(rb'^namespace W113Vega13\.C00\.N(\d+)$',b,re.M)]
            require(ids==entry['leaves'],'leaf module inventory differs');out.write(body(b))
        join=(src/'H1Cell00.lean').read_bytes();require([q.decode() for q in re.findall(rb'^import (\w+)$',join,re.M)]==list(manifest['modules']),'join import order differs')
        require(re.search(rb'^theorem solved : ChildRouter.SolvesCell 0 := CanonicalCaseTable.transfer 0 true solve0$',join,re.M),'wrong C00 whole-cell conclusion')
        out.write(body(join))
    require(digest(filename)==want,'reconstructed full Lean source differs')
    forms={int(k):[int(v) for v in m.split(b',')] for k,m in re.findall(rb'^def l(\d+) : Linear 13 := !\[([^\]]+)\]$',full,re.M)}
    require(0 in forms and all(len(f)==13 and set(f)<={-1,1} for f in forms.values()),'unexpected split form')
    total=forms[0]==[1]*13
    require(all(set(f)=={-1,1} for i,f in forms.items() if i or not total),'a constant cut outside the ancestral mass normalizer needs an explicit proof')
    return total,stats,want

def main(worker,archive,receipt_path,output,tools=None,temporary=None):
    if sys.flags.optimize:raise ValueError('exact verification requires Python assertions enabled')
    worker=worker.resolve();archive=archive.resolve();receipt_path=receipt_path.resolve();output=output.resolve()
    tools=tools.resolve() if tools else worker/'release/physical/tools'
    output.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=temporary,prefix='w113-c00-physical-') as directory:
        workspace=Path(directory);release=prepare(worker,tools,workspace);total,stats,want=restore(archive,read(receipt_path),workspace)
        stage=workspace/'official';stage.mkdir();env=dict(os.environ,VEGA_REGION='0',VEGA_DEST=str(stage),VEGA_PAIR_LEMMAS=str(release/'pair-lemmas.lean'));env.pop('VEGA_NEGATIVE00_SOURCE',None)
        subprocess.run([sys.executable,'-S',str(release/'geo_terminals.py')],env=env,check=True)
        subprocess.run([sys.executable,'-S',str(release/'audit_physical.py'),'0',str(stage)],env=env,check=True)
        verified=read(stage/'C00-physical-audit.json')
        require(verified['registered_parent']==TARGET and verified['original_lean_sha256']==want and verified['known_total_mass_gate']==total,'wrong public root or branch normalization')
        expect=stats['leaves']-int(total)
        require(verified['leaf_certificates_matched_verbatim']==expect and verified['infeasible_mass_normalizer_leaves']==int(total) and verified['uncovered_leaves']==verified['overlapping_leaves']==0,'physical certificate coverage discrepancy')
        with tempfile.TemporaryDirectory(dir=output.parent,prefix='c00-packet-') as publish:
            dest=Path(publish)/'packet'
            subprocess.run([sys.executable,'-S',str(release/'pack_physical.py'),'0',str(stage),str(dest)],env=env,check=True)
            man=read(dest/'manifest.json');require(man['region']==0 and digest(dest/'sources.tar.xz')==man['sha256'],'packaged source integrity')
            require('reductions/'+TARGET+'.R1.lean' in man['paths'],'missing root C00 geometric subreduction')
            require(all(v['file'].startswith(('proofs/'+TARGET+'.','reductions/'+TARGET+'.')) for v in man['physical_cases']),'an emitted file belongs to another outer cell')
            shutil.copyfile(stage/'C00-physical-audit.json',dest/'physical-audit.json')
            receipt={'source_archive_sha256':digest(archive),'source_receipt_sha256':digest(receipt_path),'regional_lean_sha256':want,'registered_parent':TARGET,'public_archive_sha256':man['sha256'],'source_nodes':stats['tree_nodes'],'source_leaves':stats['leaves'],'physical_leaf_certificates':expect,'mass_normalizer':total,'public_file_count':len(man['paths']),'maximum_bytes':verified['largest_source'],'official_checker_status':'ready for the separate upstream Lean checker'}
            dump(dest/'generation-receipt.json',receipt)
            if output.exists() and any(output.iterdir()):
                require(read(output/'generation-receipt.json')==receipt and digest(output/'sources.tar.xz')==man['sha256'],'existing output has different proof bytes')
                for p in dest.iterdir():require((output/p.name).is_file() and digest(p)==digest(output/p.name),'existing output does not match its receipt')
            else:
                if output.exists():output.rmdir()
                dest.replace(output)
    print(json.dumps(receipt,sort_keys=True),flush=True);return receipt

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--worker',type=Path,required=True);parser.add_argument('--archive',type=Path,required=True);parser.add_argument('--receipt',type=Path,required=True);parser.add_argument('--output',type=Path,required=True);parser.add_argument('--tools',type=Path);parser.add_argument('--temporary',type=Path)
    args=parser.parse_args();main(args.worker,args.archive,args.receipt,args.output,args.tools,args.temporary)
