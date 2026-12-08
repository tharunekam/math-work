"""Prepare an independently replayable multi-file composition from W843's four clean-fork blobs."""
import argparse
import hashlib
from pathlib import Path
import shutil

PARENT = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2"
BLOBS = (
    "3818e521f3020643138b22193a0210face07fe30",
    "1d07b183165b2eea4a24f12d8e2353ec90e48775",
    "0bd838f93913b711aeafb071827763229acdb325",
    "32548b70f6d43840966d134c91b5f1ae5d2d7e27",
)
GAP = "OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1"
MASS = "OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1"

def stage(fork, bridge, output):
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(bridge, output / "MassBridge.lean")
    headers = f"import OMAReductions.R_{PARENT.replace('.', '_')}\nimport Mathlib\n"
    for i, oid in enumerate(BLOBS, 1):
        raw = (fork / "proofs" / f"{PARENT}.H{i}.lean").read_bytes()
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid
        source = raw.decode("utf-8")
        assert source.startswith(headers)
        ns = f"W843Replay.Source{i}"
        body = source[len(headers):]
        # H4's single absolute reference points to a declaration in that same source.
        # All other absolute references in this input refer to Mathlib.
        local = "_root_.Fleet687."
        if i == 4:
            assert body.count(local) == 1
            body = body.replace(local, f"_root_.{ns}.Fleet687.")
        else:
            assert local not in body
        (output / f"Component{i}.lean").write_bytes(
            (headers + "\nnamespace " + ns + "\n" + body + "\nend " + ns + "\n").encode())
    imports = [f"import W843Replay.Component{i}" for i in range(1, 5)]
    imports.append("import W843Replay.MassBridge")
    proof = "\n".join(imports) + "\n\n" + f"theorem W843Replay.registered_mass : {MASS} :=\n" + (
        "  Fleet687.ClassicalGap.registered_mass_of_signed_reduction\n"
        "    W843Replay.Source1.OMA.solution W843Replay.Source2.OMA.solution\n"
        "    W843Replay.Source3.OMA.solution W843Replay.Source4.OMA.solution\n\n"
        "#print axioms W843Replay.registered_mass\n")
    (output / "RegisteredMass.lean").write_bytes(proof.encode())
    gap_imports = "\n".join(imports[:4])
    reduction = "OMA.R_" + PARENT.replace(".", "_") + ".main"
    children = " ".join(f"W843Replay.Source{i}.OMA.solution" for i in range(1, 5))
    gap = (gap_imports + f"\n\ntheorem W843Replay.registered_gap : {GAP} :=\n"
           + f"  {reduction} {children}\n\n#print axioms W843Replay.registered_gap\n")
    (output / "RegisteredGap.lean").write_bytes(gap.encode())

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    stage(args.fork, args.bridge, args.output)
