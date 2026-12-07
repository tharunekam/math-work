from pathlib import Path
import hashlib,json,re
d=Path(__file__).resolve().parent
modules=['PrefixPlaneSums','PackedWordLanes','WordCountBlock','WideWordCount','ByteWordCount','WordMaskQuotient','WordMaskFast','WordRankWindow','WordCountComplete','WordCountChunked','WordPopFinset','WordCountBoundary']
rows=[]
for name in modules:
    source=(d/(name+'.lean')).read_bytes()
    receipt=json.loads((d/(name+'.receipt.json')).read_text())
    assert receipt['exit']==0 and receipt['source_sha256']==hashlib.sha256(source).hexdigest(),name
    assert 'sorryAx' not in receipt['stdout'] and 'error:' not in receipt['stdout'],name
    axioms=set()
    for item in re.findall(r'depends on axioms: \[([^\]]*)\]',receipt['stdout']):
        axioms.update(x.strip() for x in item.split(',') if x.strip())
    assert axioms<= {'propext','Classical.choice','Quot.sound'},(name,axioms)
    objects=[]
    for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
        p=d/(name+suffix)
        if p.exists():
            raw=p.read_bytes();assert raw,name+suffix
            objects.append({'file':p.name,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()})
    assert any(x['file'].endswith('.olean') for x in objects)
    rows.append({'module':name,'source_bytes':len(source),'source_sha256':hashlib.sha256(source).hexdigest(),'source_git_blob':hashlib.sha1(b'blob '+str(len(source)).encode()+b'\x00'+source).hexdigest(),'receipt_sha256':hashlib.sha256((d/(name+'.receipt.json')).read_bytes()).hexdigest(),'exit':receipt['exit'],'axioms':sorted(axioms),'objects':objects})
out={'status':'NATIVE_KERNEL_ACCEPTED','conclusion':'For every natural mask and width, W844.PackedWordLanes.packedCount equals the number of its set bits below that width. Each internal word-count window has at most 65520 bits. Seven literal numerical tests include widths 65520, 65535, 65536 and 524286.','native_version':'4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6','finite_basis':'The 256 byte values are checked with decide +kernel. Word decomposition proves all 65536 words, then induction proves the full arbitrary finite window.','registered_candidate_status':'The direct first-window source is assembled with the original 30 numerical rows and awaits its own original checker.','modules':rows}
(d/'word-candidate/complete-kernel-graph.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(rows),'native modules','source',sum(r['source_bytes'] for r in rows),'bytes','objects',sum(x['bytes'] for r in rows for x in r['objects']))
