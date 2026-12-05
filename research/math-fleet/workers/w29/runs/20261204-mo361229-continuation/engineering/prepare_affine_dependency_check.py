"""Reproduce the kernel dependency report from the immutable accepted affine research receipt."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile

ENGINEERING = Path(__file__).resolve().parent
WORKER = ENGINEERING.parents[2]
PRIME_SHA256 = "4ad6e7561b47371100c2eeb4dbda45662b8add0506f1b1bafb84f48db9950b60"
AFFINE = WORKER / "verification-generic-line-counting/receipts/47488953749.json"
AFFINE_SHA256 = "21b1cdde7d6aadc8072cf0f3144d75e18fc7e8efba1af0d5f989506bdc393ec3"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-receipt", type=Path, help="Raw ZIP for the six-module positive-characteristic kernel run 47490064760")
    args = parser.parse_args()
    if args.prime_receipt:
        data = args.prime_receipt.read_bytes()
        expected = PRIME_SHA256
        lane = WORKER / "verification-sqrt-error-threshold"
    else:
        envelope = json.loads(AFFINE.read_bytes())
        data = base64.b64decode(envelope["receipt"], validate=True)
        expected = AFFINE_SHA256
        lane = WORKER / "verification-bertini"
    if digest(data) != expected:
        raise ValueError("Kernel receipt differs from the checked immutable archive")
    report = (ENGINEERING / "affine_kernel_dependencies.lean").read_bytes()
    with ZipFile(io.BytesIO(data)) as receipt:
        request = json.loads(receipt.read("probe_request.json"))
        hashes = dict(request["research_modules"])
        hashes[request["source_input"]] = request["source_sha256"]
        for filename, sha in hashes.items():
            original = receipt.read(filename)
            if digest(original) != sha:
                raise ValueError("Accepted Lean source changed: " + filename)
            instrumented = original + report
            (lane / filename).write_bytes(instrumented)
            if filename == request["source_input"]:
                request["source_sha256"] = digest(instrumented)
            else:
                request["research_modules"][filename] = digest(instrumented)
        (lane / "probe_driver.py").write_bytes(receipt.read("probe_driver.py"))
    request["purpose"] = ("Record exact checked proof-term dependencies and Lean source positions "
                          "for the verified roots named in this request.")
    (lane / "probe_request.json").write_text(json.dumps(request, indent=2) + "\n")


if __name__ == "__main__":
    main()
