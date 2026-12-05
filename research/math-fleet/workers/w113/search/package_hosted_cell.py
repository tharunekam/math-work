"""Build a split, literal-replayed Lean package from one authenticated whole-cell proof.

Usage from the W113 search directory:
  python3 -S package_hosted_cell.py cell08.json cell08-source-receipt.json C08
The sibling bridge directory supplies the kernel definitions, subtree splitter
and independent literal audit. Pass --bridge-tools for a different layout.
"""
import argparse,fcntl,json,subprocess,sys
from pathlib import Path
from compile_hosted_cell import compile_packet,digest
from audit_hosted_arity import audit as audit_arity

HERE=Path(__file__).resolve().parent

def package(src,receipt,dest,bridge):
    if sys.flags.optimize:raise RuntimeError('exact proof compilation requires Python assertions enabled')
    provenance=json.loads(receipt.read_bytes());code=provenance['cell'];label=f'H1Cell{code:02}';mod=dest/'modules';dest.mkdir(parents=True,exist_ok=True)
    with (dest/'lowering.lock').open('a+') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        pre=dest/'prelowered.json'
        if pre.is_file():
            stored=json.loads(pre.read_bytes());lowered=stored['result']
            assert stored['compiler_sha256']==digest(HERE/'compile_hosted_cell.py')
            expected=provenance.get('packet_sha256',provenance.get('sha256'))
            count=provenance.get('closed_leaves',provenance.get('verified_endpoint_leaves',0)+provenance.get('verified_empty_leaves',0));policies=provenance.get('exact_endpoint_policies',provenance.get('policies'))
            assert provenance['whole_cell'] and provenance.get('open_leaves',provenance.get('unresolved_paths'))==0
            assert expected==lowered['input_sha256']==digest(src) and count==lowered['exact']['endpoint_mixture']+lowered['exact'].get('empty',0) and policies==lowered['exact']['policies']
            assert lowered['lean_sha256']==digest(dest/(label+'.lean')) and lowered['canonical_xz']['sha256']==digest(dest/(label+'-canonical.json.xz'))
            lowered['source_commit_receipt']=str(receipt);lowered['provenance']={'receipt_sha256':digest(receipt),'branch_head':provenance.get('branch_head')}
            (dest/(label+'-compilation-receipt.json')).write_text(json.dumps(lowered,indent=2)+'\n')
        else:
            lowered=compile_packet(src,dest,receipt,compress_canonical=True,mapped_input=src.stat().st_size>8*(1<<20))
    if lowered['cell']!=code:raise ValueError('source cell mismatch')
    wall=subprocess.run([sys.executable,'-S',str(HERE/'stream_split_emitted.py'),str(dest/(label+'.lean')),str(mod),'--prefix',f'H1C{code:02}','--entry',label,'--leaves','24','--bytes','120000'],check=True,text=True,stdout=subprocess.PIPE)
    archive=mod.with_suffix('.tar.xz');summary=json.loads(wall.stdout)
    if summary['sha256']!=digest(archive):raise ValueError('split archive digest mismatch')
    result=subprocess.run([sys.executable,'-S',str(HERE/'audit_hosted_modules.py'),str(mod),str(bridge)],check=True,text=True,stdout=subprocess.PIPE)
    literal=json.loads(result.stdout);(dest/'literal-replay.json').write_text(json.dumps(literal,indent=2)+'\n')
    numeric=literal['checked'][f'C{code:02}'];manifest=json.loads((mod/'manifest.json').read_bytes());assert manifest['original_sha256']==literal['lean_sha256']==lowered['lean_sha256'];assert numeric['leaves']==manifest['leaves'] and numeric['policies']==lowered['exact']['policies']
    final={'provenance':provenance,'canonicalization':lowered,'literal_replay':literal,'modules':{'entry':manifest['entry'],'context':manifest['context'],'namespace':manifest['namespace'],'independent_leaf_modules':manifest['leaf_modules'],'leaves':manifest['leaves'],'archive':f'research/math-fleet/workers/w113/bridge/H1C{code:02}-hosted-modules.tar.xz','archive_sha256':digest(archive),'archive_bytes':archive.stat().st_size,'manifest_sha256':digest(mod/'manifest.json')},'kernel_checked':False}
    arity=audit_arity(mod)
    assert arity['monolithic_sha256']==lowered['lean_sha256'] and arity['source_leaf_proofs']==numeric['leaves'] and arity['arity_checked_policies']==numeric['policies']
    final['proof_arity']=arity
    output=dest/f'C{code:02}-hosted-lowering.json';output.write_text(json.dumps(final,indent=2)+'\n');print(json.dumps(final),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path);ap.add_argument('source_receipt',type=Path);ap.add_argument('destination',type=Path);ap.add_argument('--bridge-tools',type=Path,default=HERE.parent/'bridge');args=ap.parse_args();package(args.packet,args.source_receipt,args.destination,args.bridge_tools)
