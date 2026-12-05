"""Split generated finite-map proofs into separately checkable Lean modules.

Reads a retained source and writes the original module name as a pure import
aggregator in OUTPUT. Each source theorem retains its public namespace.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


def oid(source):
    raw = source.encode()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def split_module(source, module):
    if not re.fullmatch(r"ElevenMaps[0-9]+Part[0-9]+", module):
        raise ValueError("Input must be a generated eleven-vertex maps module")
    namespace = re.search(r"^namespace (.+)$", source, re.MULTILINE).group(1)
    ending = "end " + namespace
    start = source.index("private theorem pairs")
    head = source[:start]
    body = source[start:source.rindex(ending)]
    matches = list(re.finditer(r"^private theorem pairs(\d+) :", body, re.MULTILINE))
    if not matches:
        raise ValueError("No complete finite proof rows")
    new = {}
    for i, m in enumerate(matches):
        row = int(m.group(1))
        piece = body[m.start():matches[i+1].start() if i+1<len(matches) else len(body)].rstrip()
        if len(re.findall(r"^theorem row" + str(row) + " :", piece, re.MULTILINE)) != 1:
            raise ValueError("Proof and normalization disagree for row " + str(row))
        name = module + "Row" + format(row,"02")
        new[name] = head + piece + "\n\n" + ending + "\n"
    new[module] = "".join("import FleetHelpers." + n + "\n" for n in new)
    return new


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    source = args.original.read_text()
    files = split_module(source,args.original.stem)
    args.output.mkdir(parents=True,exist_ok=True)
    for name, contents in files.items():
        (args.output / (name + ".lean")).write_text(contents)
    print(json.dumps({"original":oid(source),"files":{n+".lean":oid(s) for n,s in files.items()}},
                     indent=2))
