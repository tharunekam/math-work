"""Retrieve the two original tables and verify bytes before running the census."""
from hashlib import sha256
from pathlib import Path
import subprocess

base = ("https://bmatschke.github.io/solving-classical-diophantine-equations/"
        "s-integral-points-on-elliptic-curves-of-bounded-conductor/")
files = {
    "sIntegralPoints__maxN1000_n20.txt": "da02f438b09ddf089dff299efc834795892610f4214d145888d132246aee91eb",
    "sIntegralPoints__maxN100_n10000.txt": "582f084ce2274127dbaedc4ded6202b2c17530c131862328cdaa8980705582b3",
}
for name, digest in files.items():
    response = subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                               "--retry", "2", base+name], check=True, capture_output=True)
    assert sha256(response.stdout).hexdigest() == digest
    Path(__file__).with_name(name).write_bytes(response.stdout)
