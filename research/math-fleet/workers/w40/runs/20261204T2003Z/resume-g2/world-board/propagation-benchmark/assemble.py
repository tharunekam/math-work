"""Inline the measured arity-specialized propagation into the original physical certificate."""
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "6b0fab7bdc91841539cc22f3f4564be4a537b9fb66824adea6ab962a23373bc7"
FILES = {"TrieUpdate.lean":"f5b6aa34319fa4b49ad476cdf3925e4173bae9dc", "TrieFastSweep.lean":"c57eade3433b2786bac39a8289b37dc2d447425b"}


def main():
    original, dest = map(Path,sys.argv[1:])
    raw = lzma.decompress(original.read_bytes())
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("Unexpected original proof")
    text = raw.decode()
    pieces = []
    for name,pin in FILES.items():
        path = HERE.parent / "trie" / name
        got = subprocess.check_output(["git","hash-object",str(path)],text=True).strip()
        if got != pin:
            raise ValueError("Changed proof of geometric propagation equivalence")
        clean = "\n".join(x for x in path.read_text().splitlines() if not x.startswith(("import ","#print axioms ")))
        pieces.append(clean.strip()+"\n")
    start = "namespace W40WaveTape\n"
    exp = "sweep ((W40RiceTape.span page length).map read) mask old.val"
    proof = "rw [← new.property]"
    if any(text.count(k)!=1 for k in (start,exp,proof)):
        raise ValueError("Unexpected propagation boundary")
    text = text.replace(start,"\n".join(pieces)+"\n"+start)
    text = text.replace(exp,"W40TrieFastSweep.sweepFast"+exp[len("sweep"):])
    text = text.replace(proof,"rw [← new.property,W40TrieFastSweep.sweepFast_eq]")
    if text.count("theorem OMA.solution :")!=1 or text.count(" := advance ")!=220:
        raise ValueError("Changed target or transition sequence")
    raw = text.encode()
    if len(raw)>524288:
        raise ValueError("Too large for upstream")
    dest.parent.mkdir(exist_ok=True,parents=True)
    dest.write_bytes(raw)
    enc=lzma.compress(raw,preset=6)
    dest.with_suffix(".lean.xz").write_bytes(enc)
    info={"original":PIN,"source_sha256":sha256(raw).hexdigest(),"source_bytes":len(raw),
          "compressed_sha256":sha256(enc).hexdigest(),"compressed_bytes":len(enc),
          "stages":220,"visits":52664,"worlds":17329,
          "measured_comparator_run":47471631042,"inputs":FILES}
    dest.with_suffix(".json").write_text(json.dumps(info,indent=2)+"\n")
    print(json.dumps(info),flush=True)


if __name__=="__main__":
    main()
