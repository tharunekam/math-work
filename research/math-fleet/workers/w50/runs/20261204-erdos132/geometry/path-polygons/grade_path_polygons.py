"""Authenticate the finite computation and grade its stock-Lean counterpart."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args])


def main():
    src = Path(__file__).resolve().parent
    work = Path(sys.argv[1]).resolve()
    build, receipt = work/"build", work/"receipt"
    build.mkdir(parents=True, exist_ok=True)
    receipt.mkdir(parents=True, exist_ok=True)
    files = [
        (src, "PathPolygonBounds.lean", "e3fd3131755f351569f340d0c8b5442ab348df94"),
        (src.parent/"diameter-gap-star", "induced-path-polygon-bounds.js", "a51a3daf18cc0ab72f70cfaf9f2110185dc9e164"),
    ]
    for path, name, blob in files:
        data = git(path, "show", "HEAD:./"+name)
        raw = b"blob "+str(len(data)).encode()+b"\0"+data
        assert hashlib.sha1(raw).hexdigest() == blob
        (build/name).write_bytes(data)
    expected = {"threshold":"1969/1250","polygons":200,"vertex_pairs":8100,
                "maximum_squared_separation":{"numerator":"15170278967452656675883949521",
                                             "denominator":"45874443162240000000000000000"}}
    out = subprocess.check_output(["node", "induced-path-polygon-bounds.js"],cwd=build)
    assert json.loads(out) == expected
    (receipt/"rational-polygon-check.json").write_bytes(out)
    source = (build/"PathPolygonBounds.lean").read_text(encoding="utf8")
    assert not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b",source)
    exports = re.findall(r"^#print axioms (\S+)$",source,re.M)
    assert len(exports)==3
    (receipt/"source.txt").write_bytes(git(src,"rev-parse","HEAD"))
    (receipt/"formal-project.txt").write_text("9097e2f90e66d2f6244209cb1c07f7120d17ec53\n")
    if "--sources-only" in sys.argv:
        return
    subprocess.run([sys.executable,str(src.parent.parent/"checks"/"grade-eleven-fields.py"),
                    "PathPolygonBounds"],cwd=build,check=True)
    row=json.loads((receipt/"PathPolygonBounds.json").read_bytes())
    assert row["exit_status"]==0 and row["clean"]
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in row["lean"]
    assert re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",row["stdout"],re.M)==exports
    shutil.copyfile(build/"PathPolygonBounds.olean",receipt/"PathPolygonBounds.olean")
    (receipt/"object-sha256.txt").write_text(hashlib.sha256((build/"PathPolygonBounds.olean").read_bytes()).hexdigest()+"\n")


if __name__=="__main__":
    main()
