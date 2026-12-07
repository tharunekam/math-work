"""Rebuild one proof module from its immutable original and its checked packed-digit generator."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile
from project_fast import convert, ORIGINAL

here=Path(__file__).resolve().parent
source=here.parent/'cutoff139.zip'
assert sha256(source.read_bytes()).hexdigest()==ORIGINAL
with ZipFile(source) as z:
    for name in sys.argv[1:]:
        raw=z.read('sources/'+name+'.lean')
        out,names=convert(raw)
        (here/(name+'.lean')).write_bytes(out)
        (here/(name+'.conversion.json')).write_text(json.dumps({'module':name,'input_sha256':sha256(raw).hexdigest(),
            'output_sha256':sha256(out).hexdigest(),'exact_public_declarations':len(names),'public':names},indent=2)+'\n')
