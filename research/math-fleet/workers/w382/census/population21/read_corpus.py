"""Stream the complete sorted population-21 corpus and verify all integer identities."""
import hashlib
import json
from pathlib import Path
import struct

HERE=Path(__file__).resolve().parent

def words():
    plan=json.loads((HERE/"manifest.json").read_bytes())
    digest=hashlib.sha256()
    previous=0
    count=0
    for item in plan["chunks"]:
        assert item["first"]==count and item["prior"]==previous
        raw=(HERE/item["name"]).read_bytes()
        assert len(raw)==item["bytes"] and hashlib.sha256(raw).hexdigest()==item["sha256"]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==item["blob"]
        delta=shift=0
        for byte in raw:
            delta+=(byte&127)<<shift
            if byte>=128:
                shift+=7
                assert shift<49
                continue
            assert delta>0 and (shift==0 or byte!=0)
            previous+=delta
            assert previous<2**45 and previous.bit_count()==21
            digest.update(struct.pack("<Q",previous))
            count+=1
            yield previous
            delta=shift=0
        assert shift==0 and count==item["stop"] and previous==item["last"]
    assert count==plan["masks"]==8281508
    assert digest.hexdigest()==plan["unpacked_uint64_le_sha256"]

if __name__=="__main__":
    count=0
    for word in words():
        assert all(not (word & (word>>d) & (word>>(2*d)) & (word>>(3*d))) for d in range(1,15))
        count+=1
    print(json.dumps({"masks":count,"unique":count,"physical_width":45,"population":21,"exit_status":0}))
