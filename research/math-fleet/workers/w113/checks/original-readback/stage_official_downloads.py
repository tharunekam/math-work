"""Recover returned original verdict ZIPs through the authenticated GitHub download reference."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
import tempfile
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import Request, urlopen


def recover(source, directory):
    ident = source["artifact_id"]
    assert type(ident) is int and ident > 0 and 0 < source["size"] <= 2_000_000
    target = directory / (str(ident) + ".zip")
    address = urlsplit(source["url"])
    assert address.scheme == "https" and (address.hostname or "").endswith(".oaiusercontent.com")

    def validate(path):
        with path.open("rb") as original:
            return (path.stat().st_size == source["size"]
                    and "sha256:" + hashlib.file_digest(original, "sha256").hexdigest() == source["digest"])

    if target.is_file() and validate(target):
        return ident
    request = Request(source["url"], headers={"User-Agent":"W113 independent original-verdict transport"})
    scratch = None
    try:
        with tempfile.NamedTemporaryFile(prefix="original-",dir=directory,delete=False) as dest:
            scratch = Path(dest.name)
            try:
                with urlopen(request,timeout=70) as body:
                    data = body.read(source["size"]+1)
            except HTTPError as error:
                raise ValueError("Official original archive %d HTTP %d" % (ident,error.code)) from None
            dest.write(data)
        if not validate(scratch):
            raise ValueError("Original archive %d failed its registered size or SHA256" % ident)
        scratch.replace(target)
        return ident
    finally:
        if scratch is not None:
            scratch.unlink(missing_ok=True)


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir(parents=True,exist_ok=True)
    selected = json.load(sys.stdin)
    if len({r["artifact_id"] for r in selected}) != len(selected):
        raise ValueError("Repeated original artifact registration")
    with ThreadPoolExecutor(min(3,len(selected))) as executor:
        verified = list(executor.map(lambda r:recover(r,directory),selected))
    print(json.dumps(sorted(verified)))
