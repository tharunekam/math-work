"""Run the real request-reader and candidate-copy commands in an isolated sparse-checkout fixture."""
import argparse
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import tempfile
import yaml

def verify(root, workflow):
    job=yaml.safe_load(workflow.read_text())["jobs"]["verify"]
    steps=job["steps"]
    early=steps[0]["with"]
    paths=[p.lstrip("/") for p in early["sparse-checkout"].splitlines()]
    request_rel=next(p for p in paths if p.endswith("/official-request.json"))
    request=json.loads((root/request_rel).read_bytes())
    with tempfile.TemporaryDirectory() as td:
        work=Path(td);evidence=work/early["path"]
        for name in paths:
            src=root/name;dest=evidence/name
            if not src.is_file():raise ValueError(f"missing sparse input {name}")
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.symlink_to(src.resolve())
        output=work/"github-output"
        env=os.environ|job["env"]|{"GITHUB_OUTPUT":str(output)}
        def run(script):
            p=subprocess.run(["bash","-e","-c",script],cwd=work,env=env,capture_output=True,text=True)
            if p.returncode:raise ValueError(p.stderr[-800:] or p.stdout[-800:])
        reader=next(s for s in steps if s.get("id")=="request")
        run(reader["run"])
        emitted=dict(line.split("=",1) for line in output.read_text().splitlines())
        if emitted!={k:request[k] for k in ["upstream_base","formal_conjectures","cache_commit"]}:
            raise ValueError("revision reader did not emit the exact pinned revisions")
        materialize=next(s["run"] for s in steps if "scoped_batch.py\" materialize" in s.get("run",""))
        # The next command starts the network-dependent canonical stage, after the raw inputs have been copied.
        before,_,_=materialize.partition('python3 "$staged/scoped_batch.py" materialize')
        if not before or "cp " not in before:raise ValueError("no candidate staging commands")
        run(before)
        matches=[p for p in evidence.rglob("official-request.json") if not p.is_symlink()]
        if len(matches)!=1 or json.loads(matches[0].read_bytes())!=request:
            raise ValueError("candidate-copy step did not stage the same request read by the selector")
        staged=matches[0].parent/request["submission_xz"];data=staged.read_bytes();raw=lzma.decompress(data)
        if (len(data),sha256(data).hexdigest(),len(raw),sha256(raw).hexdigest())!=(
                request["submission_xz_bytes"],request["submission_xz_sha256"],request["submission_bytes"],request["submission_sha256"]):
            raise ValueError("staged archive and source hashes do not match the request")
        return {"workflow":workflow.name,"workflow_sha256":sha256(workflow.read_bytes()).hexdigest(),
                "sparse_inputs":len(paths),"upstream_base":emitted["upstream_base"],"source_bytes":len(raw),"source_sha256":sha256(raw).hexdigest()}

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("repository",type=Path);p.add_argument("workflow",type=Path);args=p.parse_args()
    print(json.dumps(verify(args.repository,args.workflow),indent=2))
