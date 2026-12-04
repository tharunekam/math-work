from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
for packet in json.loads((root/'packets.json').read_text()):
    data=bytearray()
    for part in packet['parts']:
        raw=(root/part['path']).read_bytes()
        assert len(raw)==part['bytes'] and hashlib.sha256(raw).hexdigest()==part['sha256']
        data.extend(raw)
    assert len(data)==packet['bytes'] and hashlib.sha256(data).hexdigest()==packet['sha256']
    out=root/packet['filename'];out.write_bytes(data)
    print(out.name,len(data),packet['sha256'])
