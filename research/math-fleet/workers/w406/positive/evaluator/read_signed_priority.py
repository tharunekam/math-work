"""Read the live signed queue for W844 and the registered W406 continuations."""
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

p = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
files = ["reductions/" + p + ".R1.lean", "reductions/" + p + ".R1.H1.R1.lean"]
files.extend("proofs/" + p + ".R1.H" + str(i) + ".lean" for i in (2, 3, 4))
base = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1"
files.extend(f"proofs/{base}.H{arm}.R1.H3.R1.H{child}.lean" for arm in (3,4) for child in range(1,5))
base_url = "https://www.lefttosolve.com/api/queue?"
url = base_url + urlencode({"view": "earliest", "paths": ",".join(files)})
request = Request(url, headers={"Accept": "application/json", "User-Agent": "W406-W844-signed-priority-readback"})
with urlopen(request, timeout=30) as stream:
    response = json.load(stream)
if response.get("live") is not True or not isinstance(response.get("earliest"), dict):
    raise ValueError("the authoritative queue response is incomplete")
Path("results/signed-priority.json").write_text(json.dumps({"paths": files, "url": url, "response": response}, indent=2) + "\n", encoding="utf-8")
