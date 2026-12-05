"""Verify original producer arithmetic and authenticate every byte of an official C00 source serialization."""
import argparse, hashlib, json, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
SEARCH=HERE if (HERE/'endpoint_frontier.py').is_file() else HERE.parent/'w113-endpoint/research/math-fleet/workers/w113/search'
sys.path.insert(0,str(SEARCH))
import endpoint_frontier as ep

def main(repo,ref,cache,temporary,normalized,structural,output):
    with tempfile.TemporaryDirectory(dir=temporary,prefix='c00-audit-finalize-') as scratch:
        scratch=Path(scratch);ep.load_inputs(scratch)
        # The arithmetic checker imports the shared graph and basis from the authenticated frozen solver.
        import audit_broad_c00 as numeric
        interim=scratch/'integer.json';numeric.audit(repo,ref,cache,temporary,interim)
        r=json.loads(interim.read_bytes());s=json.loads(structural.read_bytes())
        assert r['whole_cell'] and r['open_leaves']==0 and r['snapshot']==s['head'] and s['remaining']==0
        assert r['nodes']==s['total_nodes'] and r['positive_density_terms']==s['positive_density_terms']
        assert sorted((int(k),v['blob']) for k,v in r['source_blobs'].items())==sorted((v['shard'],v['oid']) for v in s['sources'])
        h=hashlib.sha256()
        with normalized.open('rb') as f:
            for data in iter(lambda:f.read(1<<20),b''):h.update(data)
        official=h.hexdigest();h.update(b'\n')
        # The independent checker terminates its canonical JSON buffer with LF.
        # endpoint_frontier.encode uses no terminator. This equality checks all preceding bytes.
        assert h.hexdigest()==r['packet_sha256'] and official==s['packet_sha256']
        r['independent_newline_terminated_buffer_sha256']=r['packet_sha256'];r['packet_sha256']=official
        r['normalized_source_bytes']=normalized.stat().st_size
        r['normalization']='endpoint_frontier.encode, sorted compact JSON without a terminator'
        r['structural_receipt_sha256']=numeric.digest(structural)
        r['finalizer_sha256']=numeric.digest(Path(__file__))
        output.parent.mkdir(parents=True,exist_ok=True)
        stage=output.with_suffix('.tmp');stage.write_text(json.dumps(r,indent=2,sort_keys=True)+'\n');stage.replace(output)
        print('independent C00 arithmetic and official source bytes verified',official,r['verified_endpoint_leaves'],r['exact_endpoint_policies'],r['quadratic_coefficient_equalities'],flush=True)
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('--ref',required=True)
    for name in ['repo','cache','temporary','normalized','structural','output']:q.add_argument('--'+name,required=True,type=Path)
    main(**vars(q.parse_args()))
