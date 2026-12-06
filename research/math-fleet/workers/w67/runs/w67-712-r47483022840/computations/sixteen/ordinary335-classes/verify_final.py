"""Check the remaining 219 -> 273 -> 335 stratum and final catalogue coverage."""
import gzip
import hashlib
import json
import tempfile
from pathlib import Path

from verify_high import CATALOG, HERE, INPUTS, execute


def verify():
    expected = json.loads((HERE / "via219.json").read_text())
    census = HERE.parent / "ordinary273-generation"
    all_words = gzip.decompress((census / "ordinary273.txt.gz").read_bytes()).splitlines(keepends=True)
    assert len(all_words) == 23712
    a,b = b"".join(all_words[:16360]), b"".join(all_words[16360:])
    assert hashlib.sha256(a).hexdigest() == "284e06cad02dd189d4b2980c1ff3511bd906d8284cebc7f43e82432de0ddb7ef"
    assert hashlib.sha256(b).hexdigest() == "faadb54b108e6ba38d724472e8be5157667b66afb31599889cfc4e468bfa5acc"
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        inputs, outputs, binary = root/"273.txt", root/"E335via219.words", root/"enumerate"
        inputs.write_bytes(b)
        execute(["cc","-O3","-o",binary,INPUTS / "enumerate.c",INPUTS / "emit.c"])
        report = execute([binary,"15","335",str(2**64-1),inputs,"-",outputs]).strip()
        assert report == expected["extension"]
        maps = json.loads(execute(["node",HERE/"map.cjs",INPUTS/"source.cjs",CATALOG,outputs]))
        assert maps == expected["maps"]
    high = json.loads((HERE/"high-parents.json").read_text())["maps"]
    via220 = json.loads((HERE/"via220.json").read_text())["maps"]
    rows = [x["counts"] for x in high + via220 + maps]
    assert len(rows)==4 and all(len(x)==958 for x in rows)
    assert all(sum(x)>0 for x in zip(*rows))
    print(json.dumps({"ordinary_extremizers_up_to_isomorphism":958,"ordinary_edges":335,
                      "maximum_deletion_sizes":[273,274,275],"last_stratum_children":69,
                      "last_stratum_classes":29}))


if __name__ == "__main__":
    verify()
