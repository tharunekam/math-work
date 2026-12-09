"""Reproduce the single direct H3 source from immutable Git objects in math-work."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("repository", type=Path)
parser.add_argument("adapter", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
worker = "research/math-fleet/workers/w9061618/research/"
data = "34997d1525021fc386925f3238a5174e11f731f8"
geometry = "0063b38e0fefda55f3f093e5dc5aa0667a85993d"
target = "OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3"
imports = "import OMAReductions." + target[4:].rsplit(".",1)[0]

def original(commit, path):
    return subprocess.check_output(["git","-C",str(args.repository),"show",commit+":"+path]).decode()

def strip(text):
    return "\n".join(line for line in text.split("\n")
                     if not line.startswith("import ") and not line.startswith("#print axioms")).strip()

def geometric(name):
    return original(geometry,worker+"survivor-indexed/"+name+".lean")

contract = original(data,worker+"v3-physical-packet/E19V3Contract.lean")
assert sha256(contract.encode()).hexdigest() == "d11a1549e8851cec1837db9aeebac9860b25a3b017679798666daa52b54c3918"
pieces = [imports + "\n" + "\n".join(l for l in contract.split("\n") if not l.startswith("#print axioms")).rstrip()]
pins = [
  [
    "E19DisjointTriples",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19DisjointTriples.lean"
  ],
  [
    "E19NineParent",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19NineParent.lean"
  ],
  [
    "E19RegisteredPalette",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19RegisteredPalette.lean"
  ],
  [
    "E19FreshMatching",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19FreshMatching.lean"
  ],
  [
    "E19PhysicalMatchingExtension",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19PhysicalMatchingExtension.lean"
  ],
  [
    "E19PalettePigeonhole",
    "1299969d0ec66234da0f186750355632540a3236",
    "research/math-fleet/workers/w9061618/research/E19PalettePigeonhole.lean"
  ],
  [
    "E19RegisteredFresh",
    "f34f937aa7d92fbe71b593a2c67c975ca7aba2c5",
    "research/lefttosolve/Erdos19.erdos_19/physical-census-reduction/E19RegisteredFresh.lean"
  ]
]
for name,ref,path in pins:
    pieces.append(strip(original(ref,path)))
pieces.append(strip(geometric("E19TripleParents")))
restricted = geometric("E19RestrictedCensus")
pieces.append(restricted[restricted.index("namespace "):restricted.index("def children")].rstrip()+"\n\n"+
              restricted[restricted.index("def onlyThree"):restricted.index("end E19RestrictedCensus")].rstrip()+
              "\n\nend E19RestrictedCensus")
patterns = geometric("E19MatchingPatterns")
pieces.append("namespace E19MatchingPatterns\nopen E19ProceduralCensus E19Unordered E19AutomaticExtension E19TransportExtension\n\n"+
              patterns[patterns.index("def apart"):patterns.index("private theorem matching_mono")].rstrip()+"\n\n"+
              patterns[patterns.index("def crossed ("):patterns.index("private theorem size_eq")].rstrip()+
              "\n\nend E19MatchingPatterns")
pieces.extend([strip(geometric("E19SmallTail")),strip(geometric("E19FourParents")),
               strip(original(data,worker+"v3-physical-packet/E19V3Eligibility.lean")),
               strip(args.adapter.read_text()),"theorem OMA.solution : "+target+" := E19V3PhysicalClosure.registered\n"])
assembled = "\n\n".join(pieces).replace("below six admit a direct five-color assignment",
                                         "below six have a direct five-color assignment").encode()
assert len(assembled) == 497544
assert sha256(assembled).hexdigest() == "320cf5e7b81049316cd1cbc71d61f908cdef86475461bc377ca2e3c550d8481c"
args.output.write_bytes(assembled)
print(len(assembled),sha256(assembled).hexdigest())
