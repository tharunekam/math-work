"""Build the single-file order-35 classification from the checked research modules."""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[4]
BASE = ROOT / "verification/session-a615"
FAST = BASE / "perfect/fast"
REPLAY = BASE / "seven-distance/replay"
W878 = ROOT / "research/math-fleet/workers/w878"
HERE = Path(__file__).resolve().parent
CAPSULE = W878 / "search/pinned-programs-capsule.json"
CAPSULE_SHA = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
TARGET = "OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1"

def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()

def capsule_file(name):
    raw = CAPSULE.read_bytes()
    assert hash_bytes(raw) == CAPSULE_SHA
    item = json.loads(raw)["files"][name]
    src = gzip.decompress(base64.b64decode(item["gzip_base64"],validate=True))
    assert hash_bytes(src) == item["sha256"]
    return src.decode()

def source(name):
    if name == "Normal35":
        return capsule_file(name + ".lean")
    for folder in [HERE, ROOT / "lemmas", W878 / "excess", FAST, BASE / "perfect/seeds",
                   BASE / "perfect/review/verified", REPLAY]:
        file = folder / (name + ".lean")
        if file.is_file():
            return file.read_text()
    raise ValueError(name)

def clean(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    assert "/-" not in src and "-/" not in src
    src = re.sub(r"(?m)^(\s*--|import |open private |#print ).*$", "", src)
    src = re.sub(r"[ \t]+--.*", "", src)
    src = "\n".join(s.rstrip() for s in src.splitlines())
    return re.sub(r"\n{3,}", "\n\n", src).strip() + "\n"

sections = {
    "ClassifierPetersen": "/-! ## Five mutually distant vertices\nThe five centers leave thirty other points. Label these by the two lifts\nof each of the fifteen edges of the Petersen graph. The missing color and\na rank in that color index a base edge. -/",
    "ClassifierPetersenGauge": "/-! Choose sheet origins on a spanning tree. Six shift bits remain.\nTo rule out different ranks as mates, it suffices to exhibit a forbidden\nlength-three transport. The next finite test covers the six bits using\nseven pairs of adjacent edges. -/",
    "ClassifierPetersenModels": "/-! Each of the eighteen surviving systems comes with a map from a canonical\nmodel. Check injectivity on points and lines, and all three incidences in\neach row. This gives relabeling by permutations of the two sets of 35. -/",
    "ClassifierPerfectStrip": "/-! ## The case of binary counts\nAssume both colors lack a distant five-clique. When every count is at most\none, six shifts of a five-vertex rail window give a strip with seven rungs.\nThe strip labels reduce the possible completions to four initial tables. -/",
    "SparseBits": "/-! ## Replay for the strip\nPacked natural numbers represent finite neighborhoods. Justify the pruning\nrules on sets before running the four finite refutations in the kernel. -/",
    "TwinsTree": "/-! ## A count of at least two\nChoose opposite roots and label both radius-three trees. In the short case\nthe first leaf in each tree coincides with the first depth-two vertex of the\nother. Extend all remaining distinct labels to permutations. -/",
    "ClassifierTwinsMatrix": "/-! Contract the six sibling pairs on each side of the matching to form a\nsix-by-six Boolean matrix. Row i occupies bits 6i through 6i+5. The following\norbit calculation gives 174 representatives under the allowed relabelings\nand interchange of the colors. -/",
    "TwinsBuild": "/-! The fourth-level labels, the chosen matching and the edges of both\ntrees determine a pair of tables. The construction only records edges\nwhose existence follows from the incidence geometry. -/",
    "TwinSemantics": "/-! ## Completion certificates\nA state keeps required and forbidden edges. Prove that the test for each\nleaf excludes a valid completion, and that every internal node covers all\nremaining possibilities. This proves soundness before any traces are read. -/",
    "TwinReplay": "/-! Run the certificates on the inputs calculated directly from the 174\nrepresentatives. Only successful Boolean evaluations yield refutations. -/"
}

def trim(name, raw):
    src = clean(raw)
    spans = {
        "ClassifierRootDistance": ("private def path0 ", "Cage70.Geometry.RootDistance"),
        "ClassifierHallGeometry": ("abbrev rowNear ", "Cage70.PartialHall"),
        "ClassifierDistantDomains": ("private theorem ball_swap ", "Cage70.PartialHall"),
        "ClassifierMaxRoot": ("def IsMaximal ", "Cage70.MaxRoot"),
        "ClassifierGlobalRoot": ("theorem rootEdges_relabel ", "Cage70.Geometry.GlobalRoot"),
        "ClassifierDistanceBalance": ("theorem interval ", "Cage70.Geometry.Balance"),
        "ClassifierPerfectStrip": ("theorem seven_of_maximal ", "Cage70.PerfectStrip"),
        "ClassifierStripStarts": ("theorem maximal_four_forces_five", "Cage70.PerfectStrip"),
    }
    if name in spans:
        stop, ns = spans[name]
        assert stop in src, name
        src = src[:src.index(stop)] + "end " + ns + "\n"
    if name == "Normal35":
        src = src[:src.index("def treeEdge ")] + src[src.index("def Supports "):src.index("def excessIndex ")] + "end Erdos64Cage35\n"
    if name == "ClassifierPerfectStrip":
        src = src[:src.index("theorem perfect_of_maximal ")] + src[src.index("private theorem opp "):]
    # Scope all numerical options to individual declarations for the stock linter.
    opts = re.findall(r"^set_option (\w+ \d+)$", src, flags=re.M)
    if opts:
        src = re.sub(r"^set_option \w+ \d+\n", "", src, flags=re.M)
        prefix = "".join("set_option " + v + " in\n" for v in opts)
        if name.startswith("SparsePilot"):
            src = re.sub(r"^theorem replay", prefix + "theorem replay", src, flags=re.M)
        elif name == "ClassifierPetersenObstruction":
            src = src.replace("theorem six_bits ", prefix + "theorem six_bits ")
        else:
            src = re.sub(r"^theorem ",prefix + "theorem ",src,flags=re.M)
    if name in sections:
        src = sections[name] + "\n" + src
    return src

def assemble():
    inputs, modules = {}, {}
    def add(name):
        if name in modules or name == TARGET or name.startswith("Mathlib"):
            return
        raw = source(name)
        inputs[name] = hash_bytes(raw.encode())
        deps = re.findall(r"^import (\w+(?:\.\w+)*)",raw,flags=re.M)
        if name == "ClassifierGlobalRoot":
            deps = ["ClassifierRootDistance","ClassifierDistanceBalance","ClassifierMaxRoot"]
        if name == "ClassifierRootDistance":
            deps = ["RootCounts"]
        for dep in deps:
            add(dep)
        modules[name] = trim(name,raw)
    for name in ["ClassifierPetersenClassification","TwinsBinary","TwinsReorder","TwinsAttach",
                 "ClassifierTwins","TwinsBuild","TwinScript","TwinJoin"]:
        add(name)
    text = "import " + TARGET + "\nimport Mathlib\n\n" + """
/-! Order-35 cubic incidence geometry. The problem reduction is by
@animeinc and @lozeio. The early incidence arguments adapt Sean McLellan's
smaller-order lemmas (@Oceanswave, PR 216508). This proof combines
paired-tree normalization, finite certificates, and the two-sheet cover
classification. -/
""" + "\n".join(modules.values())
    text += "\n#print axioms Cage70.Twins.join_replay\n"
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", text)
    assert len(text.encode()) <= 524288
    print({name:len(src.encode()) for name,src in modules.items()}, flush=True)
    return text, inputs

if __name__ == "__main__":
    text, sources = assemble()
    Path("TwinAssembly.lean").write_text(text)
    print(len(text.encode()),hash_bytes(text.encode()),len(sources))
