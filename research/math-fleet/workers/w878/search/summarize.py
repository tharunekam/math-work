"""Cross-check raw leaf-search rows, aggregate output records and hash each artifact."""
import gzip,hashlib,json,itertools
from pathlib import Path

def sha(p):
    with p.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()

def verify(folder):
    entries=[]
    for stats in sorted(folder.glob('complete-*.statistics.json')):
        s=json.loads(stats.read_text());mask=s['mask']
        if 'elapsed_seconds' not in s:continue
        pref=f'complete-{mask}';cases=folder/f'cases-{mask}.txt';raw=folder/(pref+'.rows.gz');sol=folder/(pref+'.solutions')
        nrows=nnodes=npositive=0;counts={'complete':0,'partial':0}
        digest=hashlib.sha256()
        with gzip.open(raw,'rb') as f,cases.open('rb') as cf,sol.open('rt') as sf:
            for i,(case,line) in enumerate(itertools.zip_longest(cf,f,fillvalue=None)):
                assert case is not None and line is not None
                seg=line.split()
                assert b' '.join(seg[:3])+b'\n'==case and int(seg[0])==mask
                status=seg[3].decode();counts[status]+=1
                nodes,hits=int(seg[4]),int(seg[5]);nrows+=1;nnodes+=nodes;npositive+=hits
                digest.update(line)
                # Positive witnesses are streamed in exactly the same order as the cases.
                for _ in range(hits):
                    record=sf.readline()
                    assert record.startswith(case.decode().rstrip()+' ')
            assert not sf.readline()
        assert (nrows, nnodes,npositive,counts['complete'],counts['partial']) == (s['representatives'],s['nodes'],s['solutions'],s['complete'],s['partial'])
        s.pop('elapsed_seconds');s.update(cases_sha256=sha(cases),rows_uncompressed_sha256=digest.hexdigest(),solutions_sha256=sha(sol))
        entries.append(s)
    ans={'proof_status':'numerical search; Lean soundness bridge pending','command':'python search/run_masks.py MASK...; python search/summarize.py','masks_finished':len(entries),'representatives':sum(r['representatives'] for r in entries),'nodes':sum(r['nodes'] for r in entries),'solutions':sum(r['solutions'] for r in entries),'partial':sum(r['partial'] for r in entries),'cases':entries}
    return ans

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    summary=verify(root);out=root/('enumeration-'+str(summary['masks_finished'])+'-receipt.json')
    out.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print(out.name,summary['representatives'],summary['nodes'],summary['solutions'],summary['partial'])
