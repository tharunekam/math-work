"""Restore frozen W632 rows and compare their packed forms with a full original replay."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def blob(path, spec):
    data = path.read_bytes()
    assert len(data) == spec["bytes"], path
    assert sha256(data).hexdigest() == spec["sha256"], path
    assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == spec["git"], path
    return data

def restore(packet, destination, compare):
    manifest = json.loads((packet/"manifest.json").read_bytes())
    assert set(manifest) == {"6","7","8","9"}
    for key, entry in manifest.items():
        rank = int(key)
        info = entry["original"]
        raw = b"".join(blob(packet/part["name"], part) for part in entry["parts"])
        width = (12*rank + 7)//8
        assert len(raw) == entry["bytes"] == width*info["models"] and width == entry["width"]
        assert sha256(raw).hexdigest() == entry["sha256"]
        folder = destination/("rank-"+key)
        folder.mkdir(parents=True,exist_ok=True)
        rows_path = folder/"models.ndjson"
        with rows_path.open("wb") as rows:
            for start in range(0,len(raw),width):
                word = int.from_bytes(raw[start:start+width],"little")
                model = []
                for j in range(rank):
                    word, mask = divmod(word,4096)
                    model.append(mask)
                assert word == 0
                rows.write(json.dumps(model,separators=(",",":")).encode()+b"\n")
        assert sha256(rows_path.read_bytes()).hexdigest() == info["model_sha256"]
        tape = blob(packet/entry["palette"]["name"],entry["palette"])
        assert len(tape) == 5*info["models"] and sha256(tape).hexdigest() == info["tape_sha256"]
        (folder/"palette-witnesses.bin").write_bytes(tape)
        bank = (packet/("rank-"+key+"-twelve-color-bank.ndjson")).read_bytes()
        assert sha256(bank).hexdigest() == info["bank_sha256"]
        records = [json.loads(line) for line in bank.splitlines()]
        assert len(records) == info["twelve_color_tables"]
        (folder/"twelve-color-bank.ndjson").write_bytes(bank)
        (folder/"models.txt").write_text("".join(" ".join(map(str,row))+"\n" for row,_ in records))
        (folder/"codes.txt").write_text("".join(f"{i} {code}\n" for i,(_,code) in enumerate(records)))
        (folder/"summary.json").write_text(json.dumps({"rank":rank,**info},indent=2)+"\n")
        if compare:
            other = compare/("rank-"+key)
            for name in ("models.ndjson","palette-witnesses.bin","twelve-color-bank.ndjson","models.txt","codes.txt"):
                assert (folder/name).read_bytes() == (other/name).read_bytes(), (rank,name)
        print(rank,info["models"],info["twelve_color_tables"],info["model_sha256"],flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--compare",type=Path,help="fresh output from collect-original.mjs")
    args = ap.parse_args()
    restore(HERE/"original",args.output,args.compare)
