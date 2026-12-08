"""Assemble the checked-window candidate with cached domain cardinalities."""
from hashlib import sha256
from pathlib import Path
import json
import sys

directory = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_bytes()
if sha256(source).hexdigest() != "5b62ca0fd14bcbe12a5a3d17d6710426d192a1fb7d39da3ed936707e19538cb3":
    raise ValueError("unexpected 524156-byte window/pruning source")
text = source.decode()
# This unreferred growth lemma belongs to the original development. Keep its
# source there, and omit it from the stand-alone file with a 512 KiB ceiling.
if text.count("grow_one") != 1:
    raise ValueError("the original growth lemma now has a caller")
start = text.index("theorem grow_one ")
end = text.index("\nend W402\n", start)
text = text[:start] + text[end:]
for before, after in json.loads((directory / "domain-edits.json").read_bytes()):
    if text.count(before) != 1:
        raise ValueError("the expected source site changed")
    text = text.replace(before, after)
candidate = text.encode()
if len(candidate) > 524288:
    raise ValueError("candidate exceeds the official file limit")
Path(sys.argv[2]).write_bytes(candidate)
print(len(candidate), sha256(candidate).hexdigest())
