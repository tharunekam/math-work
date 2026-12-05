"""Generate bounded Lean pages for the complete nine-site compatibility joins."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from emit_joined_parent import read_lines, render_parent


def conjoin(proofs):
    out = 'rfl'
    for proof in reversed(proofs):
        out = f'Bool.and_eq_true_iff.mpr ⟨{proof}, {out}⟩'
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('witnesses', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--shards', type=int, default=12)
    parser.add_argument('--index', type=int)
    parser.add_argument('--page', type=int)
    args = parser.parse_args()
    if args.shards < 1 or (args.index is not None and not 0 <= args.index < args.shards):
        raise ValueError('invalid shard bounds')
    base = Path(__file__).resolve().parent
    models = [line.split() for line in (base/'models.tsv').read_text().splitlines()]
    selected = set(json.loads((base/'relaxed-nine-selected.json').read_text())['chosen_ids'])
    roots = [i for i,row in enumerate(models) if int(row[2]) == 6 and i not in selected]
    singles = {r: [] for r in roots}
    adjacency = {r: defaultdict(list) for r in roots}
    witnesses = {r: {} for r in roots}
    with read_lines(args.table) as lines:
        for line in lines:
            tag, rs, *values = line.split()
            root = int(rs)
            if tag == 'S':
                singles[root].append(int(values[0]))
            elif tag == 'P':
                x,y,c = map(int,values)
                adjacency[root][x].append((y,c))
            else:
                raise ValueError('invalid table')
    with read_lines(args.witnesses) as lines:
        for line in lines:
            r,x,y,z,xy,xz,yz,w = map(int,line.split())
            t = (x,y,z,xy,xz,yz)
            if t in witnesses[r]:
                raise ValueError('duplicate triangle witness')
            witnesses[r][t] = w
    pages = []
    page = []
    weight = 0
    for r in roots:
        w = 1+len(witnesses[r])
        if page and (len(page) >= 24 or weight+w > 120):
            pages.append((page,weight))
            page = []
            weight = 0
        page.append(r)
        weight += w
    if page:
        pages.append((page,weight))
    assigned = [[] for _ in range(args.shards)]
    loads = [0]*args.shards
    for number in sorted(range(len(pages)),key=lambda i:-pages[i][1]):
        shard = min(range(args.shards),key=lambda i:loads[i])
        assigned[shard].append(number)
        loads[shard] += pages[number][1]
    args.output.mkdir(exist_ok=True,parents=True)
    for shard, numbers in enumerate(assigned):
        if args.index is not None and args.index != shard:
            continue
        for number in sorted(numbers):
            if args.page is not None and args.page != number:
                continue
            parents = pages[number][0]
            content = ['module','public import JoinCatalogueCore','public section']
            for r in parents:
                body = render_parent(r,models[r],sorted(singles[r]),adjacency[r],witnesses[r])
                content.extend(body[4:-1])
            ns = f'Erdos132.Coverage.JoinPages.P{number}'
            content.extend([f'namespace {ns}', 'open Erdos132.Coverage.JoinCatalogue',
                            'open Erdos132.Coverage.JoinReplay','set_option maxRecDepth 16384',
                            'set_option maxHeartbeats 0'])
            for r in parents:
                content.extend([
                    f'@[expose] def d{r} : Data := ⟨{r}, R{r}.profiles, R{r}.adjacency, R{r}.words⟩',
                    f'theorem ok{r} : okay d{r} = true := by',
                    f'  simpa only [okay,d{r},R{r}.parent_code] using R{r}.checked',
                ])
            content.extend([
                '@[expose] def data : List Data := ['+', '.join(f'd{r}' for r in parents)+']',
                'theorem good : data.all okay = true := '+conjoin([f'ok{r}' for r in parents]),
                f'end {ns}',f'#print axioms {ns}.good',
            ])
            (args.output/f'JoinPage{number}.lean').write_text('\n'.join(content)+'\n')
        if args.page is None:
            ns = f'Erdos132.Coverage.JoinShards.S{shard}'
            content = ['module'] + [f'public import JoinPage{k}' for k in sorted(numbers)]
            content.extend(['public section',f'namespace {ns}','open Erdos132.Coverage.JoinCatalogue',
                            'open Erdos132.Coverage.JoinPages','set_option maxRecDepth 16384',
                            '@[expose] def pages : List (List Data) := [' +
                            ', '.join(f'P{k}.data' for k in sorted(numbers)) + ']',
                            'theorem checked : pages.flatten.all okay = true :=',
                            '  flatten_checked pages (' + conjoin([f'P{k}.good' for k in sorted(numbers)]) + ')',
                            f'end {ns}',f'#print axioms {ns}.checked'])
            (args.output/f'JoinShard{shard}.lean').write_text('\n'.join(content)+'\n')
    shards = range(args.shards)
    content = ['module','public import JoinRootSupport'] + [f'public import JoinShard{k}' for k in shards]
    content.extend(['public section','namespace Erdos132.Coverage.JoinAll',
                    'open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.JoinShards',
                    'set_option maxRecDepth 32768','set_option maxHeartbeats 0',
                    'set_option exponentiation.threshold 6000',
                    '@[expose] def groups : List (List Data) := [' +
                    ', '.join(f'S{k}.pages.flatten' for k in shards) + ']',
                    'theorem checked : groups.flatten.all okay = true :=',
                    '  flatten_checked groups (' + conjoin([f'S{k}.checked' for k in shards]) + ')',
                    '@[expose] def bits : Nat := ' + str(sum(1 << r for r in roots)),
                    'theorem mask_exact : rootMask groups.flatten = bits := by rfl'])
    for k in range(87):
        content.append(f'theorem block{k} : rootBlock bits {k} = true := by decide')
    content.extend([
        'theorem correct_bits : (List.range 87).all (rootBlock bits) = true := ' +
        conjoin([f'block{k}' for k in range(87)]),
        'theorem covers (i : Erdos132.Coverage.Catalogue.Id) (h : qualifies i = true) :',
        '    ∃ d ∈ groups.flatten, d.root = i := entry_of_qualifies _ _ mask_exact correct_bits i h',
        'theorem root_count : groups.flatten.length = 4925 := by rfl',
        'theorem terminal_count : (groups.flatten.map (fun d => d.words.length)).sum = 16716 := by rfl',
        'end Erdos132.Coverage.JoinAll','#print axioms Erdos132.Coverage.JoinAll.checked',
        '#print axioms Erdos132.Coverage.JoinAll.covers',
        '#print axioms Erdos132.Coverage.JoinAll.terminal_count',
    ])
    (args.output/'JoinAll.lean').write_text('\n'.join(content)+'\n')
    print(f'{len(roots)} roots, {sum(map(len,witnesses.values()))} triangles, '
          f'{len(pages)} Lean pages, {args.shards} shards')


if __name__ == '__main__':
    main()
