"""Read the signed filing queue and both first-PR maps for this exact three-file group."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
from urllib.parse import urlencode
from urllib.request import Request, urlopen

preflight = json.loads(Path(sys.argv[1]).read_text())
paths = [row[0] for row in preflight["clean_fork"]["files"]]
def get(endpoint, author=None):
    query = {"view": "earliest", "paths": ",".join(paths)}
    if author:
        query["by"] = author
    url = "https://lefttosolve.com/api/" + endpoint + "?" + urlencode(query)
    request = Request(url, headers={"User-Agent": "math-work W47 publication preflight"})
    with urlopen(request, timeout=40) as response:
        result = json.load(response)
    assert isinstance(result.get("earliest"), dict)
    if endpoint == "queue":
        assert result.get("live") is True
    return {"url": url, "response": result}
rows = [get("queue"), get("pending", "tharunekam"), get("pending", "lefttosolve2")]
print(json.dumps({"observed": datetime.now(timezone.utc).isoformat(), "paths": paths, "views": rows,
                  "clear_at_observation": not any(row["response"]["earliest"] for row in rows)}))
