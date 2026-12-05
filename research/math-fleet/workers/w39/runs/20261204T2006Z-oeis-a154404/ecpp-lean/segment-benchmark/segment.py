#!/usr/bin/env python3
"""Prepare three adjacent prefix segments of the ACTUAL first ECPP scalar.

Usage: python3 segment.py head.json output_dir
No primality oracle, PRP test or large scalar verification is called. Each
consumed unit inverse and each affine endpoint is checked independently.
The resulting Lean files are exact arithmetic propositions with literal data.
"""
import hashlib
import json
import sys
from pathlib import Path

def main():
    src, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=True)
    row = json.loads(src.read_bytes())
    if row["row"] != 1 or row["normalized_source"] != "ac6b376d456d0fad240121676befa32ddb8c8e3b":
        raise ValueError("wrong affine source")
    n, a, b, q, x, y = (int(row[k]) for k in ("n","a","b","q","qx","qy"))
    bits = bin(q)[2:]
    if n.bit_length() != 6286 or len(bits) != 6280:
        raise ValueError("unexpected subject or scalar")
    def oncurve(P):
        return P is None or (P[1]**2 - P[0]**3 - a*P[0] - b) % n == 0
    Q = (x,y)
    if not oncurve(Q):
        raise ValueError("input off curve")
    def add(P,T,inverses):
        if P is None: return T
        if T is None: return P
        x,y = P
        u,v = T
        if x == u:
            if (y+v) % n == 0: return None
            if y != v: raise ValueError("invalid tangent")
            d, num = (2*y) % n, (3*x*x+a) % n
        else:
            d, num = (u-x) % n, (v-y) % n
        inv = pow(d, -1, n)
        if d*inv % n != 1:
            raise ValueError("non-unit denominator")
        inverses.append(inv)
        slope = num*inv % n
        z = (slope*slope-x-u) % n
        w = (slope*(x-z)-y) % n
        if not oncurve((z,w)):
            raise ValueError("arithmetic output off curve")
        return z,w
    def point(P):
        return ".infinity" if P is None else "(.affine " + hex(P[0]) + " " + hex(P[1]) + ")"
    manifest = []
    R, start = None, 0
    for width in (8,16,32):
        initial, inverses = R, []
        window = bits[start:start+width]
        for bit in window:
            R = add(R,R,inverses)
            if bit == "1":
                R = add(R,Q,inverses)
        module = "Head" + str(width)
        witness = "[" + ",\n    ".join(map(hex,inverses)) + "]"
        source = f"""import VerifiedSegment
namespace W39TraceBench
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem {module} : Hex.ECPP.replayBits
    {hex(n)} {hex(a)} {hex(b)} {int(window,2)}
    {point(Q)} {width} {point(initial)} {witness}
    = some ({point(R)}, []) := by rfl
#print axioms {module}
end W39TraceBench
"""
        raw = source.encode()
        (out/(module+".lean")).write_bytes(raw)
        manifest.append(dict(module=module,scalar_msb_offset=start,width=width,ones=window.count("1"),window_decimal=int(window,2),inverse_count=len(inverses),kernel_source_bytes=len(raw),source_sha256=hashlib.sha256(raw).hexdigest()))
        start += width
    (out/"Control.lean").write_text("import VerifiedSegment\nnamespace W39TraceBench\ntheorem Control : (37 : Nat) = 37 := rfl\n#print axioms Control\nend W39TraceBench\n")
    (out/"segments.json").write_text(json.dumps({"subject_bits":n.bit_length(),"child_bits":len(bits),"segments":manifest},indent=2)+"\n")
if __name__ == "__main__":
    main()
