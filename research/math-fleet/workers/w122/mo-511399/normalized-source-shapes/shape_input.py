from pathlib import Path
import gzip,json,sys
p=Path(sys.argv[1]);file=gzip.open(p,'rt') if p.suffix=='.gz' else p.open()
with file:
    for line in file: print(*json.loads(line)[0])
