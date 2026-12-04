"""Rebuild and verify the archived H2 alternatives from a durable math-work direct-h2 packet."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


PROOF = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.lean"
LAUNCHED = "384fb48cb19932700fbc94b0a0820e20256df47235a2209847d87dc771441100"
MANIFEST = "1d191914983de82d49c62b4a95b01b989dc3fd1f16cabbf9f169ec532a0eac71"
SCRIPTS = {
    "profile_h2.py": "3388f67a5ba54ba7fb92802c4de9165b62f56f4742bd45f9f646b41d51e4d6d5",
    "optimize_h2.py": "6e1ba2e107adda31c422a0002e3b202bd8aec2f2f9d666c59f0379bcda1b32fe",
    "specialize_decode.py": "ace4b2bb11b43e93f778043645a440fd3c643436681642eecbadf09c41806680",
}
PROFILES = {
    "profile-9.json": "440ec32d8e9dbedcf325b05522e911882b4262be6c39e0c99d7a395b8a9a0c1a",
    "profile-21.json": "b9ff0eb5b487f97f7ee1eb3693a027c24d32d91a9124847f71cb7c900ba3133a",
    "profile-45.json": "3cf30cf29c6431f424a6d86cc1febe20c374f7b2afd26d7d46cd74ea09cef6fd",
    "profile-46.json": "fc9b209864ad0996e197b258a3a1478b994bc7499b8aea57cbdbd40e7d40e9ff",
    "profile-summary.json": "653e86d89c67113639d5fd913c7343c082c458e84ffb81676229c94bf119307b",
}
VARIANTS = {
    "alternative": "254f6ba448e5e791b88523ce37e2a6e5bdd0afd79097bb4b9cb128fdc4032260",
    "decode-only": "6e010f7a7f93586a94adfdc547f58ab0d35294c1904cae2c39470b390340e068",
    "selector-and-decode": "c52c314e84d8184e2d7982e3eed20b409975c3652c0ee536cd00cfc6064dc22b",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expect(path, expected):
    actual = sha(path)
    if actual != expected:
        raise ValueError(f"Wrong bytes in {path}: expected {expected}, found {actual}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet", type=Path, required=True, help="The committed direct-h2 directory")
    cli.add_argument("--scripts", type=Path, default=Path(__file__).resolve().parent,
                     help="Directory containing the three pinned Python generators (defaults to beside this wrapper)")
    cli.add_argument("--out", type=Path, required=True, help="Directory for regenerated profiles, evidence and proofs")
    args = cli.parse_args()
    original = args.packet / "submission.lean"
    manifest = args.packet / "inputs/manifest.json"
    expect(original, LAUNCHED)
    expect(manifest, MANIFEST)
    rows = json.loads(manifest.read_bytes())
    if {r["seq"] for r in rows} != {11177, 11178, 11179, 11180, 11232}:
        raise ValueError("The candidate input set must match the five committed H2 sources")
    with tempfile.TemporaryDirectory(prefix="green14-h2-reproduction-") as temporary:
        root = Path(temporary)
        packet = root / "green14_h2_direct"
        (packet / "proofs").mkdir(parents=True)
        (packet / "inputs").mkdir()
        shutil.copyfile(original, packet / "proofs" / PROOF)
        shutil.copyfile(manifest, packet / "inputs/manifest.json")
        for row in rows:
            name = f"{row['seq']}.lean"
            path = args.packet / "inputs" / name
            expect(path, row["sha256"])
            shutil.copyfile(path, packet / "inputs" / name)
        work = root / "w42_green14_perf"
        work.mkdir()
        for name, checksum in SCRIPTS.items():
            expect(args.scripts / name, checksum)
            shutil.copyfile(args.scripts / name, work / name)
        for name in SCRIPTS:
            subprocess.run([sys.executable, "-I", str(work / name)], cwd=work, check=True)
        expected = dict(PROFILES)
        expected.update({f"{folder}/{PROOF}": value for folder, value in VARIANTS.items()})
        for relative, checksum in expected.items():
            expect(work / relative, checksum)
        for relative in ["equivalence.json", "decode-equivalence.json"]:
            expected[relative] = sha(work / relative)
        for relative, checksum in expected.items():
            dest = args.out / relative
            if dest.exists():
                expect(dest, checksum)
        for relative in expected:
            dest = args.out / relative
            if not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(work / relative, dest)
    print(json.dumps({"input_sha256": LAUNCHED, "verified_outputs": expected}, indent=2))


if __name__ == "__main__":
    main()
