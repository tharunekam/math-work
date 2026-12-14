"""Independent row682 transport reader. Performs no Lean execution."""
import base64, gzip, hashlib, json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent
LOG_PINS = {
    "original-proof.log": (2801480, "57bc3a1aa6ec7ab89c42af7866f84b05ee55fd4cf0f93a7ddb0e675fd575d74a"),
    "collector.log": (474417, "64f44ad4fd9a1e02bfa8b1430f8965de34f1b6c94786d6fa44d02acceb4d27fa"),
}
def sha(raw): return hashlib.sha256(raw).hexdigest()
def gitblob(raw): return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def checked_log(name):
    raw=(ROOT/name).read_bytes()
    n,h=LOG_PINS[name]
    assert len(raw)==n and sha(raw)==h, ("raw log pin",name,len(raw),sha(raw))
    return raw.decode("utf-8")
def stripped_lines(text):
    return [re.sub(r"^\ufeff?\d{4}-\d\d-\d\dT\S+ ", "", line) for line in text.splitlines()]
def recover():
    packets={}
    current=None
    for line in stripped_lines(checked_log("original-proof.log")):
        if not line.startswith("ROW682_TEXT_EXPORT_"): continue
        tag, data=line.split(" ",1)
        rec=json.loads(data)
        if tag=="ROW682_TEXT_EXPORT_BEGIN":
            assert current is None
            stage=rec["stage"]
            assert stage in ("prepared","complete") and stage not in packets
            assert rec["schema"]=="e1052-row682-text-transport-v1"
            assert rec["encoding"]=="gzip+base64" and rec["chunk_characters"]==12000
            assert rec["native_acceptance_inferred"] is False
            current={"envelope":rec,"chunks":[]}
        elif tag=="ROW682_TEXT_EXPORT_CHUNK":
            assert current is not None
            assert set(rec)=={"stage","index","data"}
            assert rec["stage"]==current["envelope"]["stage"] and type(rec["index"]) is int
            assert rec["index"]==len(current["chunks"])
            assert re.fullmatch(r"[A-Za-z0-9+/]*={0,2}",rec["data"])
            current["chunks"].append(rec["data"])
        elif tag=="ROW682_TEXT_EXPORT_END":
            assert current is not None and rec==current["envelope"]
            chunks=current["chunks"]
            assert len(chunks)==rec["parts"]
            assert all(len(x)==12000 for x in chunks[:-1]) and 0<len(chunks[-1])<=12000
            encoded="".join(chunks)
            packed=base64.b64decode(encoded,validate=True)
            assert base64.b64encode(packed).decode()==encoded
            assert {"bytes":len(packed),"sha256":sha(packed)}==rec["compressed"]
            raw=gzip.decompress(packed)
            assert {"bytes":len(raw),"sha256":sha(raw)}==rec["payload"]
            payload=json.loads(raw)
            assert payload["schema"]=="e1052-row682-complete-text-export-v1"
            assert payload["session"]=="sess-20261214-0559-qx4d" and payload["stage"]==rec["stage"]
            assert payload["native_acceptance_inferred"] is False
            assert len(payload["files"])==rec["files"] and len(payload["binary_artifact_entries"])==rec["binary_entries"]
            members={}
            for f in payload["files"]:
                path=f["path"]
                assert isinstance(path,str) and path and not path.startswith("/")
                assert all(x not in ("",".","..") for x in path.split("/")) and path not in members
                assert set(f)=={"path","bytes","sha256","base64"} and type(f["bytes"]) is int
                data=base64.b64decode(f["base64"],validate=True)
                assert base64.b64encode(data).decode()==f["base64"]
                assert len(data)==f["bytes"] and sha(data)==f["sha256"], ("file pin",path)
                assert data.decode("utf-8").encode("utf-8")==data
                members[path]={"bytes":len(data),"sha256":sha(data),"git_blob":gitblob(data)}
            for f in payload["binary_artifact_entries"]:
                path=f["path"]
                assert path and not path.startswith("/") and path not in members
                assert all(x not in ("",".","..") for x in path.split("/"))
                assert f["reason"] in ("native_object_retained_in_complete_artifact","non_utf8_retained_in_complete_artifact")
                members[path]={"bytes":f["bytes"],"sha256":f["sha256"],"native_body_not_in_text_export":True}
            packets[rec["stage"]]={"envelope":rec,"payload":payload,"raw":raw,"compressed":packed,"members":members}
            current=None
        else: raise AssertionError(("unexpected transport tag",tag))
    assert current is None and set(packets)=={"prepared","complete"}
    return packets
if __name__=="__main__":
    packets=recover()
    if len(sys.argv)==2 and sys.argv[1] in packets:
        sys.stdout.buffer.write(packets[sys.argv[1]]["raw"])
    else:
        print(json.dumps({stage:{"envelope":p["envelope"],"text_bytes":sum(x["bytes"] for x in p["payload"]["files"]),"member_count":len(p["members"]),"names":[x["path"] for x in p["payload"]["files"]]} for stage,p in packets.items()},sort_keys=True))
