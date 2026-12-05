"""Generate the numerical data; render_anchor.py rechecks all inequalities as integers."""
import argparse
import json
from pathlib import Path
import sys
from parity import bits
from verify_fiber import initial


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('w128_adaptive',type=Path,help='adaptive/ at W128 ea256c557a19175ef7970286c71faa34f7479641')
    parser.add_argument('out',type=Path)
    parser.add_argument('--reverse',action='store_true')
    parser.add_argument('--limit',type=int,default=3200)
    args=parser.parse_args()
    sys.path.insert(0,str(args.w128_adaptive.resolve()))
    import lp
    prepare=lp.prepare
    lp.prepare=lambda n,bank:[row for row in prepare(n,'verified') if row[1]==4]
    search=lp.Search(90,40,'four')
    even,_,_=initial(args.reverse)
    yes=bits([2*i for i in range(45) if even>>i&1])
    tree=search.visit(yes,0,args.limit)
    args.out.write_text(json.dumps(tree,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':search.nodes,'leaves':search.leaves,'even_mask':even}))


if __name__=='__main__':main()
