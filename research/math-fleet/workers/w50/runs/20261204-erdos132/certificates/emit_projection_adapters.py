"""Generate bounded Lean checks for every raw-to-canonical coordinate adapter."""
import argparse
import lzma
from pathlib import Path

from emit_projection_cells import conjunction


def read_rows(path):
    with lzma.open(path, 'rt') as lines:
        for line in lines:
            tag, *values = line.split()
            k, *rest = map(int, values)
            if tag == 'S':
                base, target, order, palette = rest
                yield (k, False, base, 0, 0, target, 0, 0, order, palette)
            elif tag == 'P':
                base, first, shade, target, tfirst, tshade, order, palette = rest
                yield (k, True, base, first, shade, target, tfirst, tshade, order, palette)
            else:
                raise ValueError('unknown projection type')


def term(row):
    return '⟨' + ','.join(str(x).lower() for x in row) + '⟩'


def emit_page(rows, number, output):
    ns = f'Erdos132.Coverage.AdapterPages.P{number}'
    lines = ['module', 'public import ProjectionAdapter', 'public section', f'namespace {ns}',
             'open Erdos132.Coverage.ProjectionAdapter', 'set_option maxRecDepth 16384',
             'set_option maxHeartbeats 0']
    chunks = [rows[i:i+8] for i in range(0, len(rows), 8)]
    for j, chunk in enumerate(chunks):
        lines += [f'@[expose] def rows{j} : List Adapter := [' +
                  ','.join(term(row) for row in chunk) + ']',
                  f'theorem ok{j} : rows{j}.all (fun a => decide (Erdos132.Coverage.ProjectionAdapter.Valid a)) = true := by decide']
    lines += ['@[expose] def blocks : List (List Adapter) := [' +
              ','.join(f'rows{i}' for i in range(len(chunks))) + ']',
              'theorem checked : blocks.flatten.all (fun a => decide (Erdos132.Coverage.ProjectionAdapter.Valid a)) = true :=',
              '  checked_flatten blocks (' + conjunction(['ok'+str(i) for i in range(len(chunks))]) + ')',
              f'end {ns}', f'#print axioms {ns}.checked']
    (output/f'AdapterPage{number}.lean').write_text('\n'.join(lines)+'\n')


def emit_aggregate(kind, number, parents, rows, output):
    if kind == 'Shard':
        ns = f'Erdos132.Coverage.AdapterShards.S{number}'
        child, prefix = 'Page', 'AdapterPages.P'
    else:
        ns = 'Erdos132.Coverage.AdapterAll'
        child, prefix = 'Shard', 'AdapterShards.S'
    groups = [f'{prefix}{i}' for i in parents]
    lines = ['module'] + [f'public import Adapter{child}{i}' for i in parents]
    lines += ['public section', f'namespace {ns}', 'open Erdos132.Coverage Erdos132.Coverage.ProjectionAdapter',
              'set_option maxRecDepth 32768', 'set_option maxHeartbeats 0',
              '@[expose] def blocks : List (List Adapter) := [' +
              ','.join(g+'.blocks.flatten' for g in groups) + ']',
              'theorem checked : blocks.flatten.all (fun a => decide (Erdos132.Coverage.ProjectionAdapter.Valid a)) = true :=',
              '  checked_flatten blocks ('+conjunction([g+'.checked' for g in groups])+')']
    if kind == 'All':
        # Count lists separately so the kernel never recurses over the full flat table.
        lines += ['theorem total_count : (blocks.map List.length).sum = '+str(rows)+' := by rfl']
    lines += [f'end {ns}', f'#print axioms {ns}.checked']
    (output/f'Adapter{kind}{number}.lean').write_text('\n'.join(lines)+'\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('adapters',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--shards',type=int,default=16)
    p.add_argument('--index',type=int)
    p.add_argument('--page',type=int)
    p.add_argument('--canary',action='store_true')
    args=p.parse_args()
    rows=list(read_rows(args.adapters))
    if len(rows)!=62762:raise ValueError('unexpected source size')
    args.output.mkdir(parents=True,exist_ok=True)
    if args.canary:
        selected=[rows[0],next(r for r in rows if r[1]),rows[-1]]
        emit_page(selected,0,args.output)
        return
    pages=[rows[i:i+128] for i in range(0,len(rows),128)]
    for n, page in enumerate(pages):
        if args.index is not None and n%args.shards!=args.index:continue
        if args.page is not None and n!=args.page:continue
        emit_page(page,n,args.output)
    for s in range(args.shards):
        if args.index is not None and s!=args.index:continue
        emit_aggregate('Shard',s,list(range(s,len(pages),args.shards)),len(rows),args.output)
    emit_aggregate('All','',list(range(args.shards)),len(rows),args.output)
    print(f'{len(rows)} adapters, {len(pages)} pages, {args.shards} shards')


if __name__=='__main__':main()
