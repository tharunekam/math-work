"""Local Git fixture support used by the immutable W67 shard-recovery regression."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
HELPER=HERE.parent/"pr_paths.py"
spec=importlib.util.spec_from_file_location("w67_fixture_census",HERE/"census.py")
c=importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
A,B="Erdos165.erdos_165","Erdos712.erdos_712"
R42="reductions/"+A+".R42.lean"
STMT="statements/"+B+".lean"
REQ={"run":721,"attempt":1}


def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],stderr=subprocess.PIPE).decode().strip()


def write(repo,name,content):
    path=repo/name
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(content+"\n")


def commit(repo,title):
    git(repo,"add","-A")
    git(repo,"commit","-qm",title)
    return git(repo,"rev-parse","HEAD")


def new_scope(root,canonical):
    path=root/(canonical+".json")
    path.write_text(json.dumps({"schema":"w67-pr-path-cohort-v1","targets":[A,B],
                               "canonical_commit":canonical},sort_keys=True)+"\n")
    return c.Cohort(path,hashlib.sha256(path.read_bytes()).hexdigest())
