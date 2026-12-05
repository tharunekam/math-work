"""Assemble source-preserving bounded imports for completed original numerical roots."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def balanced(parts):
    if len(parts) == 1:
        return parts[0]
    middle = len(parts) // 2
    return f'(ProjectionDirectRange.union {balanced(parts[:middle])} {balanced(parts[middle:])})'


def source_parts(path):
    source = path.read_text()
    header, sep, body = source.partition('public section\n')
    if not sep:
        raise ValueError(f'unexpected module structure in {path}')
    imports = []
    for line in header.splitlines():
        if line == 'module' or not line:
            continue
        match = re.fullmatch(r'(?:public )?import ([A-Za-z0-9_]+)', line)
        if not match:
            raise ValueError(f'unexpected header in {path}: {line}')
        imports.append(match[1])
    return imports, body


def write(path, text, hashes):
    path.write_text(text)
    hashes[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()


def emit(sources, output, tag, roots, low, high, chunk):
    if not re.fullmatch(r'[A-Z][A-Za-z0-9]*', tag):
        raise ValueError('tag must be a Lean module name')
    if not 1 <= chunk <= 24:
        raise ValueError('chunk size must be between 1 and 24')
    if not 0 <= low <= high < 5525 or not roots or len(set(roots)) != len(roots):
        raise ValueError('invalid window or duplicated or empty roots')
    if any(not low <= r <= high for r in roots):
        raise ValueError('root outside claimed interval')
    roots = sorted(roots)
    output.mkdir(exist_ok=True, parents=True)
    hashes, inputs, chunks, bucket_masks = {}, {}, [], []
    for start in range(0, len(roots), chunk):
        ids = roots[start:start+chunk]
        module = f'{tag}Part{len(chunks)}'
        chunks.append(module)
        imports = {'ProjectionDirectRange'}
        bodies, entries = [], []
        for root in ids:
            cls = f'ProjectionLightDischarge{root}'
            final = f'ProjectionComplete{root}'
            for name in (cls, final):
                path = sources / f'{name}.lean'
                inputs[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
                deps, body = source_parts(path)
                imports.update(d for d in deps if d != cls)
                bodies.append(body)
            entries.append(f'(ProjectionDirectRange.singleton ({root} : Catalogue.Id) '
                           f'ProjectionComplete.R{root}.classify_root)')
        bits = sum(1 << root for root in ids)
        bucket_masks.append(bits)
        ns = f'Erdos132.Coverage.{module}'
        header = ['module'] + [f'public import {d}' for d in sorted(imports)] + ['public section']
        footer = [f'namespace {ns}','set_option maxRecDepth 32768','set_option maxHeartbeats 0',
                  'set_option exponentiation.threshold 6000',
                  f'theorem covered : ProjectionDirectRange.InMask {bits} := '+balanced(entries),
                  f'end {ns}', f'#print axioms {ns}.covered']
        write(output/f'{module}.lean','\n'.join(header+bodies+footer)+'\n',hashes)
    bits = sum(bucket_masks)
    ns = f'Erdos132.Coverage.{tag}'
    main = tag+'Interval'
    lines = ['module']+[f'public import {d}' for d in chunks]+['public section',f'namespace {ns}',
        'open Erdos132.Coverage.Catalogue', 'set_option maxRecDepth 32768',
        'set_option maxHeartbeats 0', 'set_option exponentiation.threshold 6000',
        f'@[expose] def bits : Nat := {bits}',
        'theorem covered : ProjectionDirectRange.InMask bits := '+
        balanced([f'{m}.covered' for m in chunks]),
        f'theorem checked : ProjectionDirectRange.window bits {low} {high-low+1} = true := by decide',
        f'theorem classify (i : Id) (lower : {low} ≤ i.val) (upper : i.val ≤ {high})',
        '    (six : sites i = 6) (live : ReducedExcluded.excluded i = false) :',
        '    ∀ t : TriangleJoin.Triple, ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) :=',
        f'  ProjectionDirectRange.of_window bits {low} {high-low+1} covered checked i lower (by omega) six live',
        f'end {ns}',f'#print axioms {ns}.covered',f'#print axioms {ns}.checked',f'#print axioms {ns}.classify']
    write(output/f'{main}.lean','\n'.join(lines)+'\n',hashes)
    print('assembled',len(roots),'root classifications across',len(chunks),'bounded modules')
    return {'range':[low,high], 'roots':roots, 'source_sha256':hashes, 'input_sha256':inputs,
            'order':chunks+[main]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('tag')
    parser.add_argument('--first',type=int,required=True)
    parser.add_argument('--last',type=int,required=True)
    parser.add_argument('--chunk',type=int,default=4)
    args=parser.parse_args()
    roots=[int(match[1]) for file in args.sources.glob('ProjectionComplete*.lean')
           if (match:=re.fullmatch(r'ProjectionComplete(\d+)\.lean',file.name))
           and args.first<=int(match[1])<=args.last]
    record=emit(args.sources,args.output,args.tag,roots,args.first,args.last,args.chunk)
    (args.output/(args.tag+'-manifest.json')).write_text(json.dumps(record,indent=2)+'\n')
