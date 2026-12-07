"""Prepare a checksummed research checkpoint, including all generated Lean sources."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PREVIOUS=ROOT/"h4-five/accepted-five-coordinate"
TAKE_SUPPORT=["DualBox","PairMaskRows","PairMaskIndex","PairMaskAccounting","FixedPairRows",
              "SiteRows","DifferenceRows","SpectralCut","SpectralMoments","VectorGramCut"]
PREREQS=["Erdos28.erdos_28.R1","Erdos28.erdos_28.R1.H1.R3","Erdos28.erdos_28.R1.H1.R3.H1.R1"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    output=Path(sys.argv[1] if len(sys.argv)>1 else ROOT/"size53-research-checkpoint.zip").resolve()
    directory=ROOT/"prefix-energy-refinement"
    witness=directory/"certificate53.json.gz"
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        folder=Path(temp)/"packet"
        native=folder/"native"
        native.mkdir(parents=True)
        for p in HERE.glob("*.lean"):
            shutil.copy(p,native/p.name)
        for name in TAKE_SUPPORT:
            shutil.copy(ROOT/"first-large"/(name+".lean"),native)
        for name in ["AllowedCounts","FinsetAccounting","FinsetCollision"]:
            (native/(name+".lean")).write_text("import H4FinalNative\n")
        h4=next((PREVIOUS/"proofs").glob("*.lean"))
        assert sha(h4.read_bytes())=="49a5280747eafa06b4229d622b91ba08bbb42b0110be4192a5f7451a31108022"
        shutil.copy(h4,native/"H4FinalNative.lean")
        (native/"OMAReductions").mkdir()
        repo=ROOT/"audit-live-upstream.git"
        git=["git","--git-dir="+str(repo)]
        pin=subprocess.check_output(git+["rev-parse","HEAD"],text=True).strip()
        for name in PREREQS:
            raw=subprocess.check_output(git+["show",pin+":reductions/"+name+".lean"])
            (native/"OMAReductions"/("R_"+name.replace(".","_")+".lean")).write_bytes(raw)
        for p in (ROOT/"spectral-replay").glob("*.lean"):
            shutil.copy(p,native)
        def run(*args):
            subprocess.run([sys.executable,*map(str,args)],check=True)
        run(ROOT/"spectral-replay/generate.py",witness,native)
        run(HERE/"generate_states.py",witness,directory,native)
        run(HERE/"assemble_box.py",native/"boundaries.json",native/"BoxMin53.lean")
        with (folder/"recheck-packed.json").open("w") as log:
            subprocess.run([sys.executable,HERE/"replay_records.py",native],check=True,stdout=log)
        for f in ["README.md","CHECKPOINT.md","typed-replay.json","packed-replay.json",
                  "records-receipt.json","build_native_packet.py"]:
            shutil.copy(HERE/f,folder)
        (folder/"size53-decoder").mkdir()
        for f in ["generate_records.py","generate_states.py","assemble_box.py","replay_records.py",
                  "Certificate53Records.lean","Decode53.lean"]:
            shutil.copy(HERE/f,folder/"size53-decoder")
        (folder/"prefix-energy-refinement").mkdir()
        for f in ["certificate53.json.gz","audit53.py","audit53.json","Audit53.md","exact.py"]:
            shutil.copy(directory/f,folder/"prefix-energy-refinement")
        (folder/"previous-h4").mkdir()
        for f in ["verdict.json","source.sha256","git-objects.txt","exit-status.txt","complete-utc.txt"]:
            shutil.copy(PREVIOUS/f,folder/"previous-h4")
        (folder/"HOW-TO.md").write_text(
            "# Reproduce the checkpoint\n\n"
            "Read CHECKPOINT.md for the mathematical and native verification status. The three "
            f"OMA reduction dependencies were read from commit `{pin}`. The complete accepted H4 proof "
            "is bundled as H4FinalNative.lean.\n\n"
            "Use the official Lean 4.33.1 Mathlib / FormalConjectures environment, with "
            "FormalConjectures.ErdosProblems.«28» available on LEAN_PATH. From the pinned upstream Lake project run "
            "`lake env python /absolute/path/to/extracted/build_native_packet.py` to build the finite theorem and display its "
            "axiom audit. The script compiles local modules in dependency order and fails on a failed module.\n\n"
            "The Python integer replay needs only the standard library. Run "
            "`python size53-decoder/replay_records.py native` to check all packed prefix trees. "
            "Run `python prefix-energy-refinement/audit53.py prefix-energy-refinement/certificate53.json.gz` "
            "to repeat the original independent row audit.\n")
        files=sorted(p for p in folder.rglob("*") if p.is_file())
        manifest={str(p.relative_to(folder)):sha(p.read_bytes()) for p in files}
        (folder/"SHA256.json").write_text(json.dumps(manifest,indent=2)+"\n")
        with zipfile.ZipFile(output,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as archive:
            for p in sorted(folder.rglob("*")):
                if p.is_file(): archive.write(p,p.relative_to(folder))
    with zipfile.ZipFile(output) as archive:
        assert archive.testzip() is None
        manifest=json.loads(archive.read("SHA256.json"))
        assert all(sha(archive.read(name))==digest for name,digest in manifest.items())
    print(json.dumps({"path":str(output),"files":len(manifest)+1,"bytes":output.stat().st_size,
                      "sha256":sha(output.read_bytes())}))


if __name__=="__main__":
    main()
