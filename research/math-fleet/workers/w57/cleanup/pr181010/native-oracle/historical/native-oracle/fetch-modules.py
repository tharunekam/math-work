"""Extract only selected public standard library modules from the pinned Lean release."""
import binascii
import json
import struct
import subprocess
import sys
import zlib
from pathlib import Path
root=Path(__file__).resolve().parent
url='https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.zip'
def get(a,b):
    return subprocess.check_output(['curl','-fsSL','--retry','2','--max-time','40','--max-filesize',str(b-a+1),'--range',f'{a}-{b}',url])
idx=root/'zip-index.json'
if not idx.exists():
    raw=get(893903495,896280622);i=0;entries={}
    while i<len(raw):
        d=struct.unpack_from('<4s6H3I5H2I',raw,i); assert d[0]==b'PK\x01\x02'; n,e,c=d[10:13];path=raw[i+46:i+46+n].decode();i+=46+n+e+c
        if '/lib/lean/' in path:
            entries[path.split('/lib/lean/',1)[1]]=[d[7],d[8],d[9],d[16],d[4]]
    idx.write_text(json.dumps(entries,separators=(',',':')))
entries=json.loads(idx.read_bytes())
for name in sys.argv[1:]:
    if name.endswith('*'):
        for k,v in entries.items():
            if k.startswith(name[:-1]): print(k,v[2])
        continue
    crc,comp,size,offset,method=entries[name]
    path=root/'sysroot'/'lib'/'lean'/name
    if path.exists(): continue
    assert size<20_000_000
    hdr=struct.unpack('<4s5H3I2H',get(offset,offset+29))
    assert hdr[0]==b'PK\x03\x04' and method==hdr[3]
    start=offset+30+hdr[-1]+hdr[-2]
    dat=get(start,start+comp-1)
    if method==8: dat=zlib.decompress(dat,-15)
    assert len(dat)==size and binascii.crc32(dat)==crc
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(dat)
    print('fetched',name,size,flush=True)
