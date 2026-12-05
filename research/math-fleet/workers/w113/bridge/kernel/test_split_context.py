"""Verify decomposition, changes in the source, and the normal shared-to-join object handoff."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import tarfile
import subprocess

def load(path):
    spec=importlib.util.spec_from_file_location(path.stem,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

here=Path(__file__).resolve().parent
split=load(here/'split_context.py')
kernel=load(here/'kernel.py')

def reject(call,why):
    try:
        call()
    except ValueError:
        return why
    raise RuntimeError('accepted tampering: '+why)

def run(registered):
    files,report=split.partition(registered)
    original=(registered/(split.CONTEXT+'.lean')).read_bytes()
    names=[p['module'] for p in report['parts']]
    assert len(names)==99 and len(files)==100
    bad=dict(files)
    bad[names[0]]=bad[names[0]].replace(b':= ![-1,-1,1,',b':= ![1,-1,1,',1)
    controls=[reject(lambda:split.verify_layout(bad,report,original),'changed first signed coefficient')]
    bad=dict(files)
    bad[names[1]]=bad[names[1]].replace(names[0].encode(),b'H1Bridge',1)
    controls.append(reject(lambda:split.verify_layout(bad,report,original),'removed an imported prerequisite'))
    bad=dict(files)
    bad[split.CONTEXT]=split.imports([report['terminal_imports'][0]])
    controls.append(reject(lambda:split.verify_layout(bad,report,original),'dropped aggregate import'))
    promoted=copy.deepcopy(report)
    promoted['parts'][0]['source_sha256']=split.sha(files[names[0]].replace(b'roots 0 true',b'roots 0 false'))
    changed=dict(files)
    changed[names[0]]=files[names[0]].replace(b'roots 0 true',b'roots 0 false')
    promoted['parts'][0]['body_sha256']=split.sha(changed[names[0]].split(split.HEADER)[1][:-len(split.END)])
    controls.append(reject(lambda:split.verify_layout(changed,promoted,original),'changed root and recomputed local checksums'))
    normalized=b''.join(files[n][len(split.imports(p['imports'])+split.HEADER):-len(split.END)] for n,p in zip(names,report['parts']))
    assert split.BASE+split.HEADER+normalized+split.END==original
    registration=json.loads((registered/'manifest.json').read_bytes())
    # Only native-verifier transport is tested here. Distinct fixture bytes stand in for compiler outputs.
    # This stage must never be recorded as a native mathematical verdict.
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp); formal=w/'formal';stage=w/'proofs';receipts=w/'receipts'
        for p in (formal,stage,receipts):p.mkdir()
        for f in registered.iterdir():
            if f.suffix=='.lean' and f.name!=split.CONTEXT+'.lean':
                (formal/f.name).symlink_to(f.resolve())
        for f in ('manifest.json',split.CONTEXT+'.lean'):
            (stage/f).symlink_to((registered/f).resolve())
        for name,source in files.items():(formal/(name+'.lean')).write_bytes(source)
        (formal/'context-split.json').write_text(json.dumps(report))
        source_by_name={p[:-5]:d for p,d in registration['file_sha256'].items()}
        source_by_name['H1Bridge']='a'*64
        source_by_name[split.CONTEXT]=report['terminal_sha256']
        source_by_name.update({p['module']:p['source_sha256'] for p in report['parts']})
        for name,src_sha in source_by_name.items():
            records={}
            for suffix in ('.olean','.olean.private','.ir'):
                f=formal/(name+suffix);f.write_bytes(('transport fixture '+f.name).encode());records[f.name]=kernel.digest(f)
            kernel.write(receipts/(name+'.json'),{'module':name,'source_sha256':src_sha,'exit':0,'outputs':records})
        kernel.FORMAL=formal;kernel.STAGE=stage;kernel.RECEIPTS=receipts
        req={'bridge_sha256':'a'*64,'archive_sha256':'b'*64}
        result=kernel.export_region(registration,req,{'runtime':{'lean':'test fixture','github_sha':'fixture'},'target':'fixture'})
        index=json.loads((receipts/'W113Vega13-C00-olean.json').read_bytes())
        assert index['context_partition']==report and index['registered_context_sha256']==split.SOURCE
        assert index['module_sources']==source_by_name and result['modules']==len(source_by_name)==796
        archive=receipts/index['archive']
        listing=subprocess.check_output(['tar','-I','zstd -d','-tf',str(archive)],text=True).splitlines()
        assert len(listing)==len(set(listing))==2388 and set(listing)==set(index['file_sha256'])
        for n in names+[split.CONTEXT]:
            assert all(n+s in listing for s in ('.olean','.olean.private','.ir'))
    return {'registered_context_sha256':split.SOURCE,'registered_certificate_sha256':split.CERTIFICATE,'context_bytes':len(original),
            'declarations':sum(x['declarations'] for x in report['parts']),'nodes':report['nodes'],'separating_forms':report['separating_forms'],
            'leaves':report['leaves'],'unchanged_leaf_sources':report['leaf_consumer_modules'],'unchanged_root_composition':registration['entry'],
            'parts':len(names),'max_part_declarations':max(p['declarations'] for p in report['parts']),'max_dependency_depth':report['max_imported_part_depth'],
            'terminal_imports':report['terminal_imports'],'terminal_sha256':report['terminal_sha256'],'byte_exact_reconstruction':True,
            'tampering_rejected':controls,'transport_fixture_modules':len(source_by_name),'transport_fixture_object_files':len(listing),
            'fixture_verifies_native_compilation':False}
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('modules',type=Path);a.add_argument('receipt',type=Path)
    args=a.parse_args();output=run(args.modules.resolve())
    args.receipt.write_text(json.dumps(output,indent=2)+'\n');print(json.dumps(output),flush=True)
