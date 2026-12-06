"""Audit the original ratio-envelope hosted receipt, not a reconstructed verifier result."""
import hashlib, json, sys, zipfile, pathlib, time
p=pathlib.Path(sys.argv[1]); t=time.perf_counter()
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
b=p.read_bytes(); assert len(b)==10381 and sha(b)=='6867a9fe6a2358effc9286eae285cea87934a78765dc21e9caf752581b2d8750'
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None
    assert set(z.namelist())=={'actual.json','expected.json','SHA256SUMS','node-version.txt','source-commit','source-tree.txt','time.txt'} and len(z.namelist())==7
    members={n:z.read(n) for n in z.namelist()}
    assert members['actual.json']==members['expected.json']
    assert members['source-commit']==b'8501bd09836d50619a2831b63a706f0c329337e1\n'
    sums={line.split()[1]:line.split()[0] for line in members['SHA256SUMS'].decode().splitlines()}
    assert sha(members['actual.json'])==sums['verified-ratio-envelope.json']==sums['/home/runner/work/_temp/replay/actual.json']
    assert sums['ratio-envelope.mjs']=='b205aaa85d641eb87ad8e140de1110254fc1248474d8be6cedf3d2ea7df37566'
    assert b'process_exit 0\n' in members['time.txt']
    tree={line.split('\t')[1]:line.split()[2] for line in members['source-tree.txt'].decode().splitlines()}
    prefix='research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/'
    assert tree[prefix+'ratio-envelope.mjs']=='e81eb656fa1ae162251ecda99960f656bb180071'
    assert tree[prefix+'verified-ratio-envelope.json']==blob(members['expected.json'])
    report=json.loads(members['actual.json']); rows=report['reports']
    assert [r['ratio'] for r in rows]==[400,200,100,60,40,25]
    assert sum(r['rows'] for r in rows)==6250
    assert all(r['rows']==r['roughRows']+r['divisorRows'] and r['upper']>=r['lower'] for r in rows)
    assert rows[0]['upper']+1==report['previousAllTargetThreshold']
    assert all(a['lower']<=b['upper']+1 for a,b in zip(rows,rows[1:]))
    print(json.dumps({'artifact_id':15980689951,'zip_bytes':len(b),'zip_sha256':sha(b),'original_source_commit':members['source-commit'].decode().strip(),'members':{n:{'bytes':len(v),'sha256':sha(v),'git_blob':blob(v)} for n,v in members.items()},'source_blob':tree[prefix+'ratio-envelope.mjs'],'csv_blob':tree[prefix+'ratio-envelope.csv'],'csv_sha256':report['endpointSHA256'],'hosted_node':members['node-version.txt'].decode().strip(),'hosted_timing':members['time.txt'].decode(),'interval_rows':sum(r['rows'] for r in rows),'gap_checks':sum(r['testedGaps'] for r in rows),'thresholds':{str(r['ratio']):r['lower'] for r in rows},'native_audit_elapsed_seconds':time.perf_counter()-t,'audit_ok':True},indent=2))
