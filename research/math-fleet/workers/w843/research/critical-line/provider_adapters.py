"""Check source identity and apply the exact target-version Mathlib proof rewrites."""
from hashlib import sha1, sha256
from pathlib import Path


def adapted_source(name, entry, raw, spec, root):
    if entry["sha256"] != spec["original_sha256"] or entry["blob"] != spec["original_blob"]:
        raise ValueError("unexpected source identity for " + name)
    if sha256(raw).hexdigest() != entry["sha256"]:
        raise ValueError("source hash mismatch for " + name)
    revised = raw
    for change in spec["edits"]:
        old, new = change["old"].encode(), change["new"].encode()
        if revised.count(old) != change["count"]:
            raise ValueError("unexpected proof to adapt in " + name)
        revised = revised.replace(old, new)
    digest = sha256(revised).hexdigest()
    blob = sha1(b"blob "+str(len(revised)).encode()+b"\0"+revised).hexdigest()
    if digest != spec["adapted_sha256"] or (spec.get("adapted_blob",blob) != blob):
        raise ValueError("target proof source differs for " + name)
    path = Path(root)/entry["path"]
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(revised)
    return path, {"provider_blob":entry["blob"],"provider_sha256":entry["sha256"],"target_sha256":digest,"target_blob":blob}
