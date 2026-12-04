"""Encode a formerly verified paired layout as row IDs for the geometry search."""
from pathlib import Path
import json,sys
base=Path(__file__).parent;folder=base/'C181-paired-cover';raw=json.loads((folder/'rows.json').read_text());ids={tuple(key):i for i,(key,_)in enumerate(raw)if key is not None};record=json.loads(Path(sys.argv[1]).read_text());ks=[(record['center'],1,True),*map(tuple,record['optional_rows'])];Path(sys.argv[2]).write_text(' '.join(str(ids[k])for k in ks)+'\n')
