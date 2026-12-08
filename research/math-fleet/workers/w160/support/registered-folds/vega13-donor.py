"""Rebuild the four canonical ancestor reductions and restore the authenticated W110 donor."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path.cwd()
FORMAL = ROOT / "formal"
CHECKER = ROOT / "checker"
LIB = FORMAL / ".lake/build/lib/lean"
ANCESTORS = {
    "Erdos128.erdos_128.R2": "8cef00d238dafc476e6d451a3b4e9a72dc8e6344",
    "Erdos128.erdos_128.R2.H2.R2": "0ee3d707e4c2a7ee8e78439c15d9b2b0d997bc13",
    "Erdos128.erdos_128.R2.H2.R2.H2.R1": "c5c9fd124572d254e51a44405c02ad61b0c47f03",
    "Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1": "053241fe29e533a5514c7462bfdb8b9093c7a82e"
}
PARENT = "OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1"
CHILD = PARENT.replace(".", "/") + "_H2_R1.olean"
DONOR_HASH = "a3969801402035b9c056d531a0d45f6c35b1405412b99d2113836e18b2d0f65b"
WHOLE_HASH = "4637b1444400d1785eb9e51e60cc95e8c0bf499bd04acc54dec61eaf5104fdd9"


def main():
    revision = subprocess.check_output(["git", "-C", str(CHECKER), "rev-parse", "HEAD"], text=True).strip()
    assert revision == "cf897bde0934deb069a1b2205766a03c07f71a5c"
    target = FORMAL / "OMAReductions"
    target.mkdir(exist_ok=True)
    for n, oid in ANCESTORS.items():
        data = (CHECKER / "reductions" / (n + ".lean")).read_bytes()
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid
        (target / ("R_" + n.replace(".", "_") + ".lean")).write_bytes(data)
    with (FORMAL / "lakefile.toml").open("a") as out:
        out.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    subprocess.run(["lake", "build", PARENT], cwd=FORMAL, check=True)
    assert (LIB / (PARENT.replace(".", "/") + ".olean")).is_file()
    archive = ROOT / "donor/heavy-objects.tar.zst"
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == DONOR_HASH
    paths = subprocess.check_output(["tar", "--zstd", "-tf", str(archive)], text=True).splitlines()
    assert set(paths) == {"formal/.lake/build/lib/lean/" + CHILD, "formal/W110Whole.olean",
                          *("formal/W110Child"+str(i)+".olean" for i in range(1,5))}
    subprocess.run(["tar", "--zstd", "-xf", str(archive)], check=True)
    assert hashlib.sha256((FORMAL / "W110Whole.olean").read_bytes()).hexdigest() == WHOLE_HASH
    runtime = ROOT / "support/runtime.json"
    settings = json.loads(runtime.read_bytes())
    lean_path = settings["vars"]["LEAN_PATH"].split(os.pathsep)
    ordered = dict.fromkeys([str(LIB), str(FORMAL), *lean_path])
    settings["vars"]["LEAN_PATH"] = os.pathsep.join(ordered)
    runtime.write_text(json.dumps(settings) + "\n")
    (ROOT/"result/donor.json").write_text(json.dumps(dict(ancestor_commit=revision, ancestors=ANCESTORS,
        donor_run=47512451845, donor_artifact=15932000080, member_sha256=DONOR_HASH, whole_olean_sha256=WHOLE_HASH),indent=2)+"\n")


if __name__ == "__main__":
    main()
