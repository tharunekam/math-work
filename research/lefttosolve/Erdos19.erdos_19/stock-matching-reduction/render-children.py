"""Materialize both exact child sources from their pinned, SHA-verified Git blobs."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess

def render(repository, folder):
    sources = json.loads((folder/"children/source-manifest.json").read_bytes())
    target = json.loads((folder/"children.json").read_bytes())
    bodies, seen = [], set()
    for name, record in sources.items():
        source = subprocess.check_output(["git","-C",str(repository),"cat-file","blob",record["git_blob"]])
        header = f"blob {len(source)}\0".encode()
        assert sha1(header+source).hexdigest() == record["git_blob"], name
        revision_sha = subprocess.check_output(["git","-C",str(repository),"rev-parse",
                    record["ref"]+":"+record["path"]],text=True).strip()
        assert revision_sha == record["git_blob"], name
        keep=[]
        for line in source.decode("utf-8").splitlines():
            if line.startswith("import "):
                for dep in line[7:].split():
                    assert dep in seen or dep.split(".")[0] in ("Init","Mathlib"),(name,dep)
            elif not re.fullmatch(r"#print axioms [\w.']+\s*",line):
                keep.append(line)
        seen.add(name)
        bodies.append("\n".join(keep).strip())
    body="\n\n".join(bodies)+"\n"
    for i,child in enumerate(target["children"]):
        rank=[6,9][i]
        module="OMAReductions."+child["statement"][4:].rsplit(".",1)[0]
        assembled=(f"import {module}\nimport Mathlib\n\n"+body
            + "\nset_option maxRecDepth 240000 in\nset_option maxHeartbeats 0 in\n"
            + "theorem OMA.solution : "+child["statement"]+" := by\n"
            + "  exact E19ExactPartialChildren."+["six","nine"][i]
            + f" (E19NoCutsChild.complete (k := {rank}) (by decide +kernel))\n")
        src=assembled.encode("utf-8")
        assert src==(folder/"children"/child["proof_file"]).read_bytes()
        assert len(src)<=512*1024
        print(child["step"],len(src),sha256(src).hexdigest())

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("repository",type=Path)
    parser.add_argument("folder",type=Path)
    args=parser.parse_args()
    render(args.repository.resolve(),args.folder.resolve())
