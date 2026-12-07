import pathlib
import re
import hashlib

HERE = pathlib.Path(__file__).resolve().parent
NAME = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean"
INPUT = HERE.parent / "word-candidate" / "proofs" / NAME
OUTPUT = HERE / "candidate" / "proofs" / NAME


def blob(s):
    data = s.encode()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


whole = INPUT.read_text(encoding="utf-8")
assert blob(whole) == "cf7c4baf7eba968e0583dca06204b9c5a8bf2902"
fields = (HERE / "SharedWordFields.lean").read_text(encoding="utf-8")
assert blob(fields) == "8859f43da4dd64c8237dc6fd50668d3fca903f03"

i = whole.index("private theorem shift_cancel")
j = whole.index("private theorem word_rank_eq", i)
names = re.findall(r"^private (?:theorem|def) (\w+)", whole[i:j], re.M)
assert len(names) == 24
whole = whole[:i] + whole[j:]
assert all(not re.search(r"\b" + name + r"\b", whole) for name in names)

module = fields.removeprefix("import WordCountChunked\n").split("\n#print axioms")[0]
scope = "namespace W844MiddleSlice4_1.FixedPlanes"
assert whole.count(scope) == 1
whole = whole.replace(scope, module + "\n\n" + scope)

bits = re.findall(r"^(?:private )?def primeBits : ℕ := (0x[0-9a-f]+)$", whole, re.M)
assert len(bits) == 2 and bits[0] == bits[1]
whole = whole.replace("private def primeBits : ℕ := " + bits[1],
                      "private abbrev primeBits : ℕ := W844.OperandRanks.primeBits")
edits = [
    ("then W844.PackedWordLanes.packedCount z n else", "then W844.SharedWordFields.boundedCount z n else"),
    ("rw [W844.PackedWordLanes.packedCount_eq, word_rank_eq,", "rw [W844.SharedWordFields.boundedCount_eq z n hz, word_rank_eq,"),
]
for before, after in edits:
    assert whole.count(before) == 1
    whole = whole.replace(before, after)


def certificate(match):
    end, prop, body = match.groups()
    return (f"private noncomputable def certifiedDelta{end} : PLift ({prop}) := ⟨by\n{body}⟩\n\n"
            f"private theorem delta{end} : {prop} := certifiedDelta{end}.down")


pattern = r"^private theorem delta(\d+) : (.+) := by\n([\s\S]*?^      decide \+kernel)$"
whole, count = re.subn(pattern, certificate, whole, flags=re.M)
assert count == 30 and len(whole.encode()) <= 512 * 1024
assert blob(whole) == "7bb54dbebc57c8ed0c9fc11605dcf02cf4808af4"
OUTPUT.parent.mkdir(parents=True, exist_ok=True)
OUTPUT.write_bytes(whole.encode())
print(f"{OUTPUT.name}: {len(whole.encode())} bytes, Git {blob(whole)}")
