"""Independently replay physical traces at every new 45-site prefix."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "erasures"))
from verify import all_rows, verify_tree


def replay(kind, population, receipt, mapping):
    base = here.parent / "erasures"
    path = base/"spread21"/"physical-trees.jsonl.gz" if kind=="spread" else base/f"trees-{population}.jsonl.gz"
    trees = [json.loads(s) for s in gzip.decompress(path.read_bytes()).splitlines()]
    pairs = [list(map(int,s.split())) for s in mapping.read_text().splitlines()]
    expected = json.loads(receipt.read_bytes())
    assert expected["trees"] == len(trees) and expected["distinct"] == len(pairs)
    words, indices = zip(*pairs)
    hash_words = lambda xs: hashlib.sha256(("".join(str(x)+"\n" for x in xs)).encode()).hexdigest()
    assert hash_words(words) == expected["decimal_catalogue_sha256"]
    assert hash_words(indices) == expected["chosen_source_sha256"]
    assert sorted(set(words)) == list(words)
    geometry=all_rows();nodes=0;leaves=0
    for m,i in pairs:
        assert 0<=i<len(trees) and m.bit_length()<=45 and m.bit_count()==population
        assert not any(m & (m>>d) & (m>>(2*d)) & (m>>(3*d)) for d in range(1,15))
        n,l = verify_tree(trees[i][1], m, 40-population, geometry)
        nodes+=n
        leaves+=l
    return dict(dataset=kind,population=population,distinct=len(words),original_tree_nodes=nodes,
                original_tree_leaves=leaves,exit_status=0,formal_kernel=False)


if __name__=="__main__":
    kind,k,record,mapping,output=sys.argv[1:]
    result=replay(kind,int(k),Path(record),Path(mapping))
    Path(output).write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))