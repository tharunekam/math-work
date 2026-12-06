"""Produce a deterministic archive for the exhaustively enumerated positive tables."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

from classify_completions import LABELS, decode
from model_witness import check_witness, incidence_matrix, load_registered


def run(source,certs,models,dest):
    entries=[]
    totals=Counter()
    reports=[]
    for stats in sorted(source.glob('complete-*.statistics.json'),key=lambda p:int(p.name.split('-')[1].split('.')[0])):
        search=json.loads(stats.read_text());mask=search['mask']
        assert search['partial']==0 and search['complete']==search['representatives']
        raw=source/f'complete-{mask}.solutions'
        if raw.is_file():
            data=raw.read_bytes()
        else:
            data=gzip.decompress(Path(str(raw)+'.gz').read_bytes())
        lines=data.decode().splitlines()
        receipt=json.loads((certs/f'mask-{mask}.json').read_text())
        wires=gzip.decompress((certs/f'mask-{mask}.witnesses.jsonl.gz').read_bytes())
        assert hashlib.sha256(data).hexdigest()==receipt['solutions_sha256']
        assert hashlib.sha256(wires).hexdigest()==receipt['witnesses_uncompressed_sha256']
        assert len(lines)==search['solutions']==receipt['completions']
        counts=Counter()
        for i,(line,wbytes) in enumerate(zip(lines,wires.splitlines(),strict=True),1):
            relation=incidence_matrix(decode(line));w=json.loads(wbytes)
            assert check_witness(relation,w,models)
            entries.append([line,w['t'],int(w['flip']),w['p'],w['l']])
            counts[w['t']]+=1
        assert [counts[t] for t in range(3)]==receipt['by_model']
        totals.update(counts)
        reports.append({'mask':mask,'solutions':len(lines),'by_model':receipt['by_model'],
                        'solutions_sha256':receipt['solutions_sha256'],'witnesses_sha256':receipt['witnesses_uncompressed_sha256']})
    assert len(reports)==22 and len(entries)==1532 and [totals[t] for t in range(3)]==[256,872,404]
    obj={'schema':'Each entry is [raw heap-completion line, model index, flip bit, p, l]. The arrays map model vertices into Oceanswave Fin 35 coordinates.','heap_vertex_to_bipartite_vertex':LABELS,'entries':entries}
    packed=(json.dumps(obj,separators=(',',':'))+'\n').encode();compressed=gzip.compress(packed,mtime=0)
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'positive-witnesses.json.gz').write_bytes(compressed)
    report={'prerequisite_blob':'c8d6e2b17edd334aca4e02370ba035aa93f27e95','label_convention':'0..34 are points, 35..69 are lines with offset 35. Heap positions 0..30 and 31..61 are breadth-first binary trees. Positions 62..65 and 66..69 are the extra points and lines.',
            'heap_to_oceanswave':LABELS,'total_completions':len(entries),'by_model':[totals[i] for i in range(3)],'masks':reports,
            'file':'positive-witnesses.json.gz','payload_sha256':hashlib.sha256(packed).hexdigest(),
            'gzip_sha256':hashlib.sha256(compressed).hexdigest()}
    (dest/'positive-inventory.json').write_text(json.dumps(report,indent=2)+'\n')
    print(len(entries),len(compressed),report['gzip_sha256'])
if __name__=='__main__':
    source,certs,reg,dest=map(Path,sys.argv[1:])
    run(source,certs,load_registered(reg),dest)
