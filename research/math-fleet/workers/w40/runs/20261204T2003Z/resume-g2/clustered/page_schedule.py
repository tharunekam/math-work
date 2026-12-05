"""Replay the actual packed boards, retaining pages which add information before conflict."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'pruned'))
from parallel_replay import positive_order
from replay_boards import initial_columns


def evaluate(page, known, active):
    changed = {}
    conflict = score = 0
    for clause in page:
        false = [changed.get(x ^ 1, known[x ^ 1]) for x in clause]
        for which, literal in enumerate(clause):
            mask = active
            for j,v in enumerate(false):
                if j != which:
                    mask &= v
            current = changed.get(literal,known[literal])
            delta = mask & ~current
            if delta:
                changed[literal] = current | delta
                score += delta.bit_count()
                conflict |= delta & changed.get(literal ^ 1,known[literal ^ 1])
    return conflict, score, changed


def schedule(pages, seed, active, greedy):
    values = seed.copy()
    result = []
    visits = cycles = 0
    while active:
        cycles += 1
        best = None
        any_effect = False
        for i,page in enumerate(pages):
            visits += 1
            closed, score, changed = evaluate(page,values,active)
            if not changed:
                continue
            if greedy:
                key=(closed.bit_count(),score,-i)
                if best is None or key > best[0]:
                    best = (key,i,closed,changed)
                continue
            result.append(i)
            any_effect = True
            for k,v in changed.items():
                values[k]=v
            active &= ~closed
            if not active:
                break
        if greedy and best is not None:
            _, i, closed, changed = best
            result.append(i)
            any_effect = True
            for k,v in changed.items():
                values[k]=v
            active &= ~closed
        if not any_effect:
            raise ValueError('Propagation stopped with unrefuted rows')
    return {'pages':result,'passes_or_greedy_choices':cycles,'probed_pages':visits}


def replay_subset(pages, seed, active, schedule):
    values=seed.copy()
    for index in schedule:
        closed, _, changed=evaluate(pages[index],values,active)
        for k,v in changed.items():
            values[k]=v
        active &= ~closed
        if not active:
            return True
    return False


def trim_schedule(pages, seed, active, schedule):
    schedule=schedule.copy()
    original=len(schedule)
    tested=0
    for width in [64,16,4,1]:
        stop=len(schedule)
        while stop>0:
            start=max(0,stop-width)
            proposal=schedule[:start]+schedule[stop:]
            tested+=1
            if replay_subset(pages,seed,active,proposal):
                schedule=proposal
            stop=start
    assert replay_subset(pages,seed,active,schedule)
    return {'pages':schedule,'tested_removals':tested,'initial_length':original,
            'clause_visits':sum(len(pages[i]) for i in schedule)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('node')
    parser.add_argument('input_dir',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--trim',action='store_true')
    parser.add_argument('--subcase',type=Path,help='Metadata for a derived subtree and its additional unit assumptions')
    args=parser.parse_args()
    manifest=json.loads((HERE/'manifest.json').read_bytes())
    if args.subcase:
        case=json.loads(args.subcase.read_bytes())
        parent=next(c for c in manifest['cases'] if c['node']==case['parent'])
        assert case['node']==args.node and case['group']==parent['group'] and case['parent_tree_sha256']==parent['tree_sha256']
    else:
        case=next(c for c in manifest['cases'] if c['node']==args.node)
    cnf=args.input_dir/'core.cnf'
    tree=args.input_dir/'stage6.tree'
    assert sha256(cnf.read_bytes()).hexdigest()==case['shared_core_sha256']
    assert sha256(tree.read_bytes()).hexdigest()==case['tree_sha256']
    literals=[list(map(int,row.split())) for row in cnf.read_text().splitlines()[1:]]
    assert all(row[-1]==0 for row in literals)
    literals=[[2*(abs(v)-1)+(v>0) for v in row[:-1]] for row in literals]
    nonunits=manifest['groups'][case['group']]['original_nonunit_count']
    pages=[literals[i:min(i+32,nonunits)] for i in range(0,nonunits,32)]
    pages += [literals[nonunits:nonunits+6],literals[nonunits+6:]]
    assert all(len(c)==1 for page in pages[-2:] for c in page)
    assert sum(map(len,pages))==len(literals)
    with TemporaryDirectory() as tmp:
        normalized=Path(tmp)/'tree'
        tokens=iter(map(int,tree.read_text().split()))
        normalized.write_text(' '.join(map(str,positive_order(tokens))))
        assert next(tokens,None) is None
        rows,initial=initial_columns(normalized,1040)
    result={'node':args.node,'group':case['group'],'rows':rows,'clauses':len(literals),
            'available_pages':len(pages),'cnf_sha256':case['shared_core_sha256'],'tree_sha256':case['tree_sha256']}
    for key,greedy in [('productive_sweeps',False),('greedy',True)]:
        record=schedule(pages,initial,(1<<rows)-1,greedy)
        record['clause_visits']=sum(len(pages[i]) for i in record['pages'])
        result[key]=record
    if args.trim:
        order=min((result[x] for x in ['greedy','productive_sweeps']),key=lambda x:x['clause_visits'])
        result['trimmed']=trim_schedule(pages,initial,(1<<rows)-1,order['pages'])
        print('trimmed',len(result['trimmed']['pages']),result['trimmed']['clause_visits'],flush=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(args.node,len(pages),[(k,len(result[k]['pages']),result[k]['clause_visits']) for k in ['productive_sweeps','greedy']])


if __name__=='__main__':
    main()
