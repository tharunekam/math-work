"""Check every completion file supplied as input, sharing the index of rooted model graphs."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

from classify_completions import ModelIndex, decode
from model_witness import load_registered


def main():
    target=Path(sys.argv[2]);target.mkdir(parents=True,exist_ok=True)
    idx=ModelIndex(load_registered(sys.argv[1]))
    for name in sys.argv[3:]:
        path=Path(name)
        mask=path.name.split('-',1)[1].split('.')[0]
        counts=Counter(); ih=hashlib.sha256(); oh=hashlib.sha256()
        opened=gzip.open if path.suffix=='.gz' else open
        output=target/f'mask-{mask}.witnesses.jsonl.gz'
        with opened(path,'rb') as entries, output.open('wb') as raw, gzip.GzipFile(fileobj=raw,mode='wb',filename='',mtime=0) as out:
            for line_no,line in enumerate(entries,1):
                ih.update(line)
                rows=decode(line.decode())
                w=idx.witness(rows)
                if w is None:
                    raise ValueError(f"unmatched search output in {path} at line {line_no}")
                counts[w['t']]+=1
                record=(json.dumps(w,separators=(',',':'))+'\n').encode()
                out.write(record);oh.update(record)
        row={'mask':int(mask),'completions':sum(counts.values()),'by_model':[counts[i] for i in range(3)],
            'solutions_sha256':ih.hexdigest(),'witnesses_uncompressed_sha256':oh.hexdigest(),
            'witnesses_gzip_sha256':hashlib.sha256(output.read_bytes()).hexdigest()}
        (target/f'mask-{mask}.json').write_text(json.dumps(row,indent=2)+'\n')
        print(mask,row['completions'],row['by_model'],flush=True)

if __name__=='__main__':
    main()
