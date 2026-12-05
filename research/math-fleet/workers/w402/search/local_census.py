"""Generate and verify the remaining short marked distances with cubic neighbor constraints."""
import argparse
import json
from pathlib import Path
import shutil
import time
from collections import deque
import subprocess
import sys

from pack_local import render
from pack_ring import read_payload
from stream_certificate import verify_archive


def census(root, output, distances):
    script = Path(__file__).with_name("chunked_search.py")
    root.mkdir(parents=True,exist_ok=True)
    output.mkdir(parents=True,exist_ok=True)
    for d in distances:
        folder = root / f"local-distance{d}"
        artifact = folder / "certificate.json.gz"
        while not artifact.exists():
            while shutil.disk_usage(root).free < 3 * 1024 * 1024:
                time.sleep(10)
            tail = deque(maxlen=30)
            with subprocess.Popen([sys.executable,str(script),"21",str(folder),"--distance",str(d),
                                   "--near-cubic","--minutes","14"], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT,text=True) as run:
                for line in run.stdout:
                    tail.append(line)
                    print(line.rstrip(),flush=True)
            if run.returncode in (-9,137) or "No space left on device" in "".join(tail):
                time.sleep(10)
                continue
            if run.returncode not in (0,2):
                raise RuntimeError(f"distance {d} generation exited with {run.returncode}")
        proof = verify_archive(artifact)
        recorded = json.loads((folder / "status.json").read_bytes())
        if any(recorded[k] != proof[k] for k in ("rows","sha256","witnesses","distance","bound")):
            raise ValueError(f"the retained certificate does not match its receipt at distance {d}")
        header,payload = read_payload(artifact,local=True)
        text,letters = render(header,payload)
        target = output / f"LocalDistance{d}.lean"
        target.write_text(text)
        print(json.dumps({"distance":d,"rows":proof["rows"],"sha256":proof["sha256"],
                          "payload_chars":letters,"source_bytes":len(text.encode())}),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("distance",nargs="+",type=int,choices=range(2,14))
    args = parser.parse_args()
    census(args.folder,args.output,args.distance)
