#!/usr/bin/env python3
"""Authenticate only the original Qx4d text transports; no proof execution."""
import base64, gzip, hashlib, json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
def unique_pairs(pairs):
    out={}
    for k,v in pairs:
        if k in out: raise AssertionError("Duplicate JSON key: "+k)
        out[k]=v
    return out
def jloads(s): return json.loads(s,object_pairs_hook=unique_pairs)
def strip_stamp(line):
    return re.sub(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?", "", line.lstrip("\ufeff"))
def recover(row):
    log = json.loads((ROOT/f"row{row}.log.json").read_text())
    expected=f"ROW{row}_TEXT_EXPORT_"
    envelopes=[]; active=None
    for raw in log.splitlines():
        line=strip_stamp(raw)
        if not line.startswith(expected): continue
        suffix, body=line[len(expected):].split(" ",1)
        event=jloads(body)
        if suffix=="BEGIN":
            assert active is None
            active={"begin":event,"chunks":[]}
        elif suffix=="CHUNK":
            assert active is not None
            active["chunks"].append(event)
        elif suffix=="END":
            assert active is not None
            assert active["begin"]==event
            active["end"]=event;envelopes.append(active);active=None
        else: raise AssertionError("Unexpected transport marker "+suffix)
    assert active is None and len(envelopes)==2
    assert [e["begin"]["stage"] for e in envelopes]==["prepared","complete"]
    recovered={}
    for env in envelopes:
        h=env["begin"];stage=h["stage"];chunks=env["chunks"]
        assert h["schema"]==f"e1052-row{row}-text-transport-v1"
        assert h["encoding"]=="gzip+base64" and h["native_acceptance_inferred"] is False
        assert h["chunk_characters"]==12000 and h["parts"]==len(chunks)
        for i,c in enumerate(chunks):
            assert c["index"]==i and c["stage"]==stage
            assert len(c["data"])==12000 if i<len(chunks)-1 else 0<len(c["data"])<=12000
        compressed=base64.b64decode("".join(c["data"] for c in chunks),validate=True)
        assert len(compressed)==h["compressed"]["bytes"] and sha(compressed)==h["compressed"]["sha256"]
        payload=gzip.decompress(compressed)
        assert len(payload)==h["payload"]["bytes"] and sha(payload)==h["payload"]["sha256"]
        text=payload.decode("utf-8");assert text.encode("utf-8")==payload
        data=jloads(text)
        recovered[stage]={"header":h,"payload":data,"payload_bytes":payload,"log_bytes":log.encode("utf-8")}
    return recovered
if __name__=="__main__":
    for row in (682,701):
        d=recover(row);out={"row":row,"stages":{}}
        for stage,e in d.items():
            p=e["payload"]
            out["stages"][stage]={"keys":list(p),"header":e["header"],"fields":{k:(list(v)[:12] if isinstance(v,dict) else {"length":len(v),"first":v[:2]} if isinstance(v,list) else v) for k,v in p.items() if k not in ("files",)},"first_files":[{k:(v[:120]+"..." if isinstance(v,str) and len(v)>120 else v) for k,v in f.items()} for f in p.get("files",[])[:3]]}
        print(json.dumps(out,separators=(",",":")))

