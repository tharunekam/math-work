"""Verify the actual 654-source PR descriptions against the upstream merger's path pattern."""
import json, re, sys, tempfile
from pathlib import Path
from batch_plan import write_packets

def main(root):
    where=Path(root); files=json.loads((where/'files.json').read_bytes());plan=json.loads((where/'batches.json').read_bytes())
    receipts={p:{'sha256':s} for p,s in files.items()};seen=set();sizes={}
    path_pattern=r"\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean)` \|"
    with tempfile.TemporaryDirectory() as temp:
        out=Path(temp)
        write_packets(out,plan,'Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1',47504853850,'fixture',receipts)
        for part in plan:
            body=(out/'batches'/part['id']/'PR-body.md').read_text()
            matches=re.findall(path_pattern,body)
            assert matches==part['paths'] and not seen.intersection(matches)
            for p in matches:assert f'| `{p}` | `{files[p]}` |' in body
            assert len(body) <= 65536
            seen.update(matches);sizes[part['id']]=len(body)
    assert seen==set(files) and len(seen)==654
    return {'source_paths_detected_by_merger':len(seen),'batch_count':len(plan),'body_characters':sizes,
            'max_body_characters':max(sizes.values()),'body_character_limit':65536}
if __name__=='__main__': print(json.dumps(main(sys.argv[1]),indent=2))
