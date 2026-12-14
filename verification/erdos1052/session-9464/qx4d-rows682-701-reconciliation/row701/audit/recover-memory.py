#!/usr/bin/env python3
"""Memory-only gzip/text recovery bridge; no Lean, network, Git or ZIP access."""
import base64, gzip, hashlib, json, pathlib, sys
root=pathlib.Path("/workspace/scratch/7fa07c0fe7ca/row701_9464_reconciliation/transport")
def binding(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
out={"schema":"row701-memory-gzip-recovery-v1","stages":{}}
for stage in ("prepared","complete"):
    envelope=json.loads((root/(stage+".envelope.json")).read_bytes())
    compressed=base64.b64decode((root/(stage+".gz.b64")).read_bytes(),validate=False)
    cb=binding(compressed)
    assert all(cb[k]==envelope["compressed"][k] for k in ("bytes","sha256"))
    raw=gzip.decompress(compressed)
    rb=binding(raw)
    assert all(rb[k]==envelope["payload"][k] for k in ("bytes","sha256"))
    payload=json.loads(raw)
    assert payload["schema"]=="e1052-row701-complete-text-export-v1" and payload["stage"]==stage
    assert payload["session"]=="sess-20261214-0559-qx4d" and payload["native_acceptance_inferred"] is False
    assert len(payload["files"])==envelope["files"] and len(payload["binary_artifact_entries"])==envelope["binary_entries"]
    records=[]; seen=set()
    for entry in payload["files"]:
        name=entry["path"]; path=pathlib.PurePosixPath(name)
        assert not path.is_absolute() and ".." not in path.parts and name not in seen
        seen.add(name)
        data=base64.b64decode(entry["base64"],validate=True)
        b=binding(data)
        assert all(b[k]==entry[k] for k in ("bytes","sha256"))
        text=data.decode("utf-8")
        assert text.encode("utf-8")==data
        records.append({"path":name,**b,"text":text})
    out["stages"][stage]={"envelope":envelope,"compressed_binding":cb,"payload_binding":rb,
        "payload_metadata":{k:v for k,v in payload.items() if k!="files"},"files":records}
encoded=(json.dumps(out,ensure_ascii=False,separators=(",",":"))+"\n").encode()
width=49152
print("ROW701_BRIDGE_META "+json.dumps({"binding":binding(encoded),"chunks":(len(encoded)+width-1)//width,"chunk_bytes":width}),flush=True)
for line in sys.stdin:
    command=line.strip()
    if command=="quit":
        print("ROW701_BRIDGE_DONE",flush=True)
        break
    index=int(command)
    piece=encoded[index*width:(index+1)*width]
    assert piece
    print("ROW701_BRIDGE_CHUNK "+json.dumps({"index":index,"bytes":len(piece),"base64":base64.b64encode(piece).decode()}),flush=True)
