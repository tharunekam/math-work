"""Independently read and remeasure the complete native direct-proof dependency artifact."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryFile
from urllib.request import Request, urlopen
from zipfile import ZipFile
import json
import re
import runpy

RUN = 47538671667
COMMIT = "812b5b08d615603e1b3bc05d91a46b302ca096e5"
ROOT = "ProfiniteDomain.profinite_completion_domain_transfer"
CAP = 524288

def digest(body):
    return sha256(body).hexdigest()

def get_binary(artifact, destination):
    req = Request(f"https://nightly.link/tharunekam/math-work/actions/artifacts/{artifact['id']}.zip",
                  headers={"User-Agent":"W29-direct-native-dependency-readback"})
    h = sha256()
    with urlopen(req, timeout=120) as response:
        while block := response.read(1 << 20):
            h.update(block)
            destination.write(block)
    assert artifact['digest'] == "sha256:" + h.hexdigest()
    destination.seek(0)

def fetch_and_unpack(artifact, output):
    with TemporaryFile() as fd:
        get_binary(artifact, fd)
        with ZipFile(fd) as z:
            compressed = z.read("probe-receipt.zip")
    output.write_bytes(compressed)

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('artifacts', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--original', type=Path, required=True)
    args=ap.parse_args()
    out=args.output
    out.mkdir(parents=True,exist_ok=True)
    artifacts=json.loads(args.artifacts.read_bytes())['artifacts']
    proof=next(a for a in artifacts if a['name']==f'w29-full-direct-dependency-probe-{COMMIT}-1')
    binary=next((a for a in artifacts if a['name']==f'w29-direct-dependency-objects-{COMMIT}'),None)
    payload=out/'probe-receipt.zip'
    fetch_and_unpack(proof,payload)
    with ZipFile(payload) as z:
        paths=z.namelist()
        pairs=dict((name,h) for h,name in (l.split('  ',1) for l in z.read('SHA256SUMS').decode().splitlines()))
        assert len(paths)==len(set(paths)) and set(pairs)==set(paths)-{'SHA256SUMS'}
        assert all(digest(z.read(n))==h for n,h in pairs.items())
        read=lambda p:json.loads(z.read(p))
        result=read('probe-result.json')
        assert result['github_sha']==COMMIT and int(result['github_run_id'])==RUN
        assert result['compiler_success'] and not result['official_checked'] and result['compiler_exit_code']==0
        assert read('runtime-before.json')==read('runtime-after.json')
        assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in result['lean_version']
        invoke=read('research-lean.invocation.json')
        assert invoke['exit_code']==0 and not invoke['timed_out']
        stream=[json.loads(l) for l in z.read('research-lean.stdout.log').splitlines() if l.strip()]
        assert not [d for d in stream if d.get('severity')=='error']
        axioms=[d['data'] for d in stream if d.get('severity')=='information' and f"'{ROOT}' depends on axioms:" in d.get('data','')]
        assert len(axioms)==1 and set(re.search(r'\[([^\]]+)\]',axioms[0],re.S)[1].replace(' ','').replace('\n','').split(','))=={'propext','Classical.choice','Quot.sound'}
        original=ZipFile(args.original)
        orig=read('probe_request.json')
        original_request=json.loads(original.read('probe_request.json'))
        modules=list(original_request['research_modules'])+['probe.lean']
        original_hash={**original_request['research_modules'],'probe.lean':original_request['source_sha256']}
        assert original_hash['probe.lean']=='dbfac62e0929c01418dd724cc912cbd2ae83319676bf78e3e5f670f62e11cec5'
        assert len(modules)==9
        collector=z.read('affine_kernel_dependencies.lean')
        src={}
        for name in modules:
            b=original.read(name)
            assert digest(b)==original_hash[name]
            assert z.read(name)==b+collector
            src[Path(name).stem]=b.decode()
        assert sum(len(s.encode()) for s in src.values())==1148549
        original.close()
        graph={};files={};loc={}
        for d in stream:
            prefix='W29_DEPENDENCY_GRAPH '
            if not d.get('data','').startswith(prefix):
                continue
            batch=json.loads(d['data'][len(prefix):])
            mod=batch['module']
            assert mod in src and mod not in files.values()
            for r in batch['rows']:
                name=r['name']
                assert name not in graph
                graph[name]=r['dependencies']
                files[name]=mod
                if r['source']:
                    loc[name]=tuple(r['source'][:4])
        assert set(files.values())==set(src)
        live=set();work=[ROOT]
        while work:
            n=work.pop()
            if n in live or n not in graph:continue
            live.add(n);work.extend(graph[n])
        ranges=defaultdict(set);missing=[]
        for n in live:
            owner=n
            while owner and owner not in loc:
                owner=owner.rpartition('.')[0]
            if owner:ranges[files[n]].add(loc[owner])
            else:missing.append(n)
        # Use the read-back's separately secured helper only to strip Lean nested
        # comments; graph traversal and interval accounting are independent here.
        strip=runpy.run_path(str(Path(__file__).with_name('prune_affine_source.py')))['without_comments']
        breakdown={}
        for mod,s in src.items():
            lines=s.splitlines(keepends=True);starts=[0]
            for line in lines:starts.append(starts[-1]+len(line))
            selected=bytearray(len(s))
            for a,b,c,d in ranges[mod]:
                begin=starts[a-1]+b;end=starts[c-1]+d
                assert 0<=begin<=end<=len(s)
                selected[begin:end]=b'\x01'*(end-begin)
            # A filled bitmap independently takes the union of ranges even when
            # generated declarations share or nest source spans.
            pieces=[strip(s[m.start():m.end()]) for m in re.finditer(b'\x01+',selected)]
            breakdown[mod]=sum(len(''.join(t.split()).encode()) for t in pieces)
        calc=read('direct-domain-source-feasibility.json')
        assert calc['reachable_constants']==len(live) and calc['graph_constants']==len(graph)
        assert set(calc['unlocated_reachable_constants'])==set(missing)
        assert {m:r['reachable_noncomment_nonwhitespace_bytes'] for m,r in calc['module_breakdown'].items()}==breakdown
        floor=sum(breakdown.values());assert calc['reachable_noncomment_nonwhitespace_bytes']==floor
        candidate=z.read('direct-sliced-candidate.lean');assert len(candidate)==calc['ordinary_pruned_candidate_bytes'] and digest(candidate)==calc['ordinary_pruned_candidate_sha256']
        ids=read('research-module-identities.json')
        objects={m+'.olean':r['compiled']['sha256'] for m,r in ids.items()}
        assert len(objects)==8 and binary
        with TemporaryFile() as fd:
            get_binary(binary,fd)
            with ZipFile(fd) as native:
                for name,h in objects.items():
                    assert digest(native.read(name))==h,name
        report={'run_id':RUN,'commit':COMMIT,'whole_theorem':ROOT,'actual_axiom_report':axioms[0],
                'registered_upstream':False,'original_module_hashes':original_hash,'original_bytes':1148549,
                'graph_constants':len(graph),'reachable_constants':len(live),'unlocated_reachable_constants':sorted(missing),
                'noncomment_nonwhitespace_reachable_source_bytes':floor,'standard_cap':CAP,'unavoidable_excess_for_this_source':floor-CAP,
                'ordinary_pruned_source_bytes':len(candidate),'ordinary_pruned_sha256':digest(candidate),
                'source_only_pruning_fits':floor<=CAP,'source_by_module':breakdown,'native_object_sha256':objects,
                'verified_receipt_members':len(pairs),'raw_receipt_sha256':digest(payload.read_bytes()),'official_artifacts':[proof,binary],
                'compiler_seconds':invoke['elapsed_seconds'],'scope':'A lower bound on retaining the tokens in the native root’s required declaration commands. Other proofs can use different mathematics.'}
        (out/'independent-direct-size-verdict.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
        print(json.dumps(report,sort_keys=True,indent=2))
if __name__=='__main__':
    main()
