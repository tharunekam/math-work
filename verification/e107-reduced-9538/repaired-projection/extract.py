"""Extract byte-for-byte the computation of complete(i) from the exact 9,538-clause proof."""
from hashlib import sha256
import json
from pathlib import Path
import sys

digest = lambda data: sha256(data).hexdigest()
SOURCE = "53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703"
# Original one-based inclusive lines, preserving private names and namespaces in one module.
SPANS = [(7,9),(332,332),(335,341),(346,346),(354,355),(373,378),(386,386),
         (392,392),(402,404),(412,418),(427,429),(437,437),(447,447),(450,462),
         (706,724),(772,772),(775,817),(873,895),(901,907),(937,941),(963,963),
         (966,1984),(1987,2190),(2218,2218),(2222,2228),(2242,2245),(2255,2255),
         (2269,2271),(2325,2326),(2329,2345),(2424,2433)]
WRAPPER = """
def replayLeaf (i : Fin 990) : Bool := decide (complete i)
def allSizes : Nat × Nat × Nat × Nat := (base.size, raw.size, selectedBase.size, selectedRaw.size)

end OMA.E107CompactProof
""".encode()
source, out = map(Path,sys.argv[1:3]); data=source.read_bytes(); assert digest(data)==SOURCE
lines=data.splitlines(keepends=True)
spans=[]; blocks=[b"import Init\n\n"]
for first,last in SPANS:
    first += sum(i < first for i in (2027,2082,2155))
    last += sum(i <= last for i in (2027,2082,2155))
    segment=b"".join(lines[first-1:last]);blocks.extend((segment,b"\n"))
    spans.append(dict(first=first,last=last,bytes=len(segment),sha256=digest(segment)))
out.mkdir(exist_ok=True,parents=True)
extracted=b"".join(blocks)+WRAPPER
proof=b"".join(lines[2451:2454])
original=b"".join(blocks)+proof+b"\nend OMA.E107CompactProof\n"
(out/"E107FixedLeaves.lean").write_bytes(extracted)
(out/"E107FixedKernelLeaves.lean").write_bytes(original)
(out/"extraction.json").write_text(json.dumps(dict(source_sha256=SOURCE,source_bytes=len(data),
    executable_excerpt_sha256=digest(extracted),proof_excerpt_sha256=digest(original),
    proof_lines=[2452,2454],proof_sha256=digest(proof),spans=spans),indent=2)+"\n")
