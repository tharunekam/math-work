"""Read the signed and ordinary priority for the three coordinated worker scopes."""
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

p = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
files = ["reductions/" + p + ".R1.lean", "reductions/" + p + ".R1.H1.R1.lean"]
files.extend("proofs/" + p + ".R1.H" + str(i) + ".lean" for i in (2, 3, 4))
base = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1"
files.extend(f"proofs/{base}.H{arm}.R1.H3.R1.H{child}.lean" for arm in (3,4) for child in range(1,5))
files.append("proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.lean")
files.extend(["reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean",
              "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean"])
files.extend("proofs/" + p + ".R1.H1.R1.H" + str(i) + ".lean" for i in (2, 3, 4))
observations = {"paths": files, "official": {}, "errors": {}}
for label, route, handles in (("signed", "queue", {}),
                              ("ordinary_excluding_worker", "pending", {"by": "tharunekam"}),
                              ("ordinary_excluding_independent", "pending", {"by": "julianibarz"})):
    url = "https://www.lefttosolve.com/api/" + route + "?" + urlencode(
        {"view": "earliest", "paths": ",".join(files), **handles})
    request = Request(url, headers={"Accept": "application/json", "User-Agent": "W406-W844-W854-public-priority"})
    try:
        with urlopen(request, timeout=30) as stream:
            response = json.load(stream)
        if not isinstance(response.get("earliest"), dict) or (
                label == "signed" and response.get("live") is not True):
            raise ValueError("incomplete official response")
        observations["official"][label] = {"url": url, "response": response}
        if label == "signed":
            observations.update({"url": url, "response": response})
    except Exception as error:
        observations["errors"][label] = str(error)
Path("results/signed-priority.json").write_text(json.dumps(observations, indent=2) + "\n", encoding="utf-8")
if observations["errors"]:
    raise SystemExit(1)
