"""Package a complete normal-1173 root and verify its entire physical preorder."""
import base64
import hashlib
import json
import subprocess
import sys
import zlib
from pathlib import Path

root=Path(__file__).resolve().parent
row=int(sys.argv[1]); destination=root/str(row)
status=max(destination.glob("status-*.json"),key=lambda f:int(f.stem.split("-")[1]))
summary=json.loads(status.read_text())
assert summary["complete"] and not summary["remaining"]
proof=(destination/"full.bin").read_bytes()
assert hashlib.sha256(proof).hexdigest()==summary["full_sha256"] and len(proof)==summary["total_nodes"]
exe=Path(sys.argv[2]).resolve()
inputs=sys.argv[3:6]
run=subprocess.run([exe,*inputs,"/dev/stdin","1572",str(row)],input=proof,stdout=subprocess.PIPE,check=True)
verdict=json.loads(run.stdout)
assert verdict["nodes"]==summary["total_nodes"] and verdict["empty_groups"]==summary["empty_groups"]
encoded=zlib.compress(proof,9)
coord=json.loads((root/"signed-coordinates.json").read_text())[str(row)]
info={"sample":323,"hypotheses":{"D112":1637,"D889":261,"joint_hyperplane_normal":1173},"original_id":row,"first_host":15766,"second_host":coord["host"],"original_quadrangle":coord["quadrangle"],
      "signed_D281_values":coord["D281"],"initial_1000_node_prefix_sha256":summary["original_1000_node_prefix"],"total_packets":summary["saved_packets"],
      "node_encoding":"Each byte is a mandatory group. Its child list is reproduced from the original physical catalogue and all signed orientations.",
      "size":len(proof),"raw_sha256":summary["full_sha256"],"zlib_sha256":hashlib.sha256(encoded).hexdigest(),"cpp_exit":run.returncode,"direct_cpp_replay":verdict,
      "original_inputs":summary["inputs"],"open":[],"pieces":[]}
prefix="normal-1173/proofs/"+str(row)
for n,start in enumerate(range(0,len(encoded),300000)):
    part=encoded[start:start+300000];name="chunk-"+str(n).zfill(3)+".base64"
    (destination/name).write_text(base64.b64encode(part).decode()+"\n")
    info["pieces"].append({"path":prefix+"/"+name,"bytes":len(part),"sha256":hashlib.sha256(part).hexdigest()})
rows=[json.loads(l) for l in (destination/"completed-packets.jsonl").read_text().splitlines()]
blob=json.dumps(rows,separators=(",",":")).encode()
info["packet_journal_raw_sha256"]=hashlib.sha256(blob).hexdigest()
info["packet_journal_zlib_base64"]=base64.b64encode(zlib.compress(blob,9)).decode()
(destination/"proof.json").write_text(json.dumps(info,indent=2)+"\n")
print(json.dumps({k:info[k] for k in ("original_id","size","raw_sha256","direct_cpp_replay")}))

