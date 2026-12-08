"""Build the full candidate and a standalone core-only checker for its new identity."""
from hashlib import sha256
from pathlib import Path
import sys

directory = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_bytes()
if sha256(source).hexdigest() != "ee798cc234ec461bfe616ca862c34eaa2f72d8f18671c373562e0c6093d3e89e":
    raise ValueError("expected the verified hash of the original packed-row source")
text = source.decode()
helper = (directory / "TwoHop.lean").read_text()
namespace = "namespace W402.EndpointMasks"
ending = "end W402.EndpointMasks"
body = helper.split(namespace, 1)[1].rsplit(ending, 1)[0]
begin = text.index("def removeLast ")
stop = text.index(ending, begin)
diagnostic = "import Init\n\n" + namespace + "\n\n" + text[begin:stop] + body + ending + "\n\n#print axioms W402.EndpointMasks.sweepPairs_eq\n"
(directory / "CheckCore.lean").write_text(diagnostic)
replacements = [
    ("def sweepRowsDepth ", body + "\ndef sweepRowsDepth "),
    ("if depth < size then sweepRows neighbors masks depth start (2^start) active else active",
     "if depth < size then sweepPairs neighbors masks depth start (2^start) active else active"),
    ("sweepDepth, sweepRows_eq neighbors masks rows]", "sweepDepth, sweepPairs_eq, sweepRows_eq neighbors masks rows]"),
]
for before, after in replacements:
    if text.count(before) != 1:
        raise ValueError("expected exactly one matching site: " + before)
    text = text.replace(before, after)
candidate = text.encode()
if len(candidate) > 512 * 1024:
    raise ValueError("candidate exceeds the stock source allowance")
(directory / "Candidate.lean").write_bytes(candidate)
print(len(candidate), sha256(candidate).hexdigest())
