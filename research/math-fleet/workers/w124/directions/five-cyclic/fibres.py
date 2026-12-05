"""All single-fibre colour inventories in the five-projection C5 construction."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement
import json
from pathlib import Path

def main():
    palette=range(1,5)
    kinds=[(e,m) for e in palette for m in palette if e!=m]
    hists=defaultdict(set);counts=Counter()
    for slots in combinations_with_replacement(range(12),6):
        q=Counter(kinds[k][0] for k in slots)
        residual=Counter((kinds[k][1]-kinds[k][0])%5 for k in slots)
        anchor=tuple(2*q[-d%5]-residual[d] for d in palette)
        if min(anchor)<0:continue
        assert sum(anchor)==6
        singleton=tuple(q[d] for d in palette)
        hists[anchor].add(singleton);counts[anchor]+=1
    all_anchor={tuple(Counter(v)[k] for k in palette) for v in combinations_with_replacement(palette,6)}
    inadmissible=sorted(all_anchor-set(hists))
    print(json.dumps(dict(anchor_histograms=len(all_anchor),feasible_anchor_histograms=len(hists),
        feasible_twelve_type_histograms=sum(counts.values()),impossible_anchor_histograms=inadmissible,
        feasible_singleton_histogram_shapes=sorted({tuple(sorted(v)) for vals in hists.values() for v in vals}))))
    Path('support.json').write_text(json.dumps([dict(anchor=a,singletons=sorted(hists[a]),admissible_slot_multisets=counts[a]) for a in sorted(hists)],separators=(',',':'))+'\n')
if __name__=='__main__':main()
