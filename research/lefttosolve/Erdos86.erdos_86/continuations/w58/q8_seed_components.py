"""Replay single-star components from four published square-free eight-cubes."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from q8_boundary_search import verify, square_masks


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("compiled_search",type=Path)
    p.add_argument("starts",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    faces=square_masks()
    seen=set()
    with TemporaryDirectory() as tmp:
        for seed in json.loads(a.starts.read_text())["seeds"]:
            mask=seed["mask"]
            verify(int(mask,16),682,faces)
            file=Path(tmp)/seed["name"]
            line=subprocess.check_output([str(a.compiled_search.resolve()),mask,"100000",str(file)],text=True)
            print(seed["name"],line.strip(),flush=True)
            if "closed yes" not in line:
                raise RuntimeError("component search did not certify closure")
            component=set(file.read_text().splitlines())
            assert mask in component
            for g in component:
                verify(int(g,16),682,faces)
            print("new labels",len(component-seen))
            seen.update(component)
    a.output.write_text("".join(h+"\n" for h in sorted(seen)))
    print("total",len(seen))


if __name__=="__main__":
    main()
