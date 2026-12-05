"""Resume a generated tree, subdividing a group when the kernel exceeds available memory."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
lean = Path(sys.argv[2]).resolve()
environment = dict(os.environ, LEAN_PATH=str(root))
records = root / "native-replay.tsv"


def write_changed(path, value):
    if not path.exists() or path.read_text() != value:
        path.write_text(value)


def separate_arithmetic(name, body):
    lines = body.splitlines(keepends=True)
    start = next(i for i,l in enumerate(lines) if l.startswith("private theorem node"))
    middle = next(i for i,l in enumerate(lines) if l.startswith("private theorem children"))
    end = next(i for i,l in enumerate(lines) if l.startswith("theorem valid"))
    state = re.search(r"-- State (\d+)",body).group(1)
    ns = "MathFleet.W406.DirectFirstCut"
    header = "import Shared\nnamespace "+ns+"\nopen MathFleet.W114.ZeroThree\nset_option maxRecDepth 32768\nset_option maxHeartbeats 10000000\n"
    imports = []
    for kind, segment in (("Price",lines[start:middle]),("Children",lines[middle:end])):
        atom = "Atom"+state+kind
        write_changed(root/(atom+".lean"), header+"".join(segment).replace("private theorem","theorem",1)+"end "+ns+"\n")
        build(atom)
        imports.append("import "+atom+"\n")
    reduced = lines[0]+"".join(imports)+"".join(lines[1:start])+"".join(lines[end:])
    write_changed(root/(name+".original"),body)
    write_changed(root/(name+".lean"),reduced)
    build(name)


def build(name):
    src = root / (name + ".lean")
    dest = root / (name + ".olean")
    if dest.is_file() and dest.stat().st_mtime >= src.stat().st_mtime:
        return
    cmd = [str(lean), "-j1", "-DwarningAsError=true", "-M", os.environ.get("LEAN_MEMORY_MB","950"), "--root=" + str(root), "-o", str(dest), str(src)]
    log = root / (name + ".out")
    with log.open("w") as out:
        rc = subprocess.run(cmd, env=environment, stdout=out, stderr=subprocess.STDOUT).returncode
    with records.open("a") as f:
        f.write(f"{name}\t{rc}\t{log.stat().st_size}\n")
    if rc == 0:
        return
    diagnostics = log.read_text()
    if rc not in (-9, 137) and not any(term in diagnostics.lower() for term in ("memory", "stack overflow")):
        raise RuntimeError(diagnostics[-2000:])
    body = src.read_text()
    blocks = re.split(r"(?m)(?=^-- State \d+\n)", body)
    if len(blocks) < 3:
        if name.startswith("Atom") and "by decide +kernel" in body:
            write_changed(root/(name+".kernel-decision"),body)
            write_changed(src,body.replace("by decide +kernel","by rfl"))
            build(name)
            return
        if "-- State " in body and "private theorem node" in body and "private theorem children" in body:
            separate_arithmetic(name,body)
            return
        raise MemoryError(f"single obligation exceeded available memory in {name}")
    header = blocks[0]
    footer = "end MathFleet.W406.DirectFirstCut"
    if footer not in blocks[-1]:
        raise ValueError("missing original namespace")
    blocks[-1] = blocks[-1].split(footer)[0]
    middle = (len(blocks)-1)//2
    previous = header.splitlines()[0].split()[1]
    for suffix, part in zip(("A","B"),(blocks[1:1+middle],blocks[1+middle:])):
        child = name+suffix
        child_header = header.replace(header.splitlines()[0], "import " + previous, 1)
        child_src = root / (child+".lean")
        write_changed(child_src,child_header+"".join(part)+footer+"\n")
        build(child)
        previous = child
    # All declarations and the final axiom check live in the imported parts.
    (root / (name+".before-split")).write_text(body)
    src.write_text("import "+previous+"\n")
    build(name)


for src in sorted(root.glob("Group[0-9][0-9][0-9].lean")):
    build(src.stem)
