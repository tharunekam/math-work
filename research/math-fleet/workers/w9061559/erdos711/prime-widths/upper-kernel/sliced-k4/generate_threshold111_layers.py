"""Generate one cardinality of split Lean proofs from the threshold-111 Hall certificate."""
from pathlib import Path
import hashlib,json,re


def emit_chunks(data, k, chunk_size=4):
    primes = data['primes']
    n = len(primes)
    states = [[(k, 0)]] + [
        [(int(h,16) & 31, int(h,16) >> 5) for h in layer]
        for layer in data['layers'][k]]
    out = ['prelude','import FastCount','import PhaseTable',
           'namespace PrimeWidth.Replay'+str(k),
           'open PrimeWidth.Hall PrimeWidth.BitSlots PrimeWidth.FastCount',
           'set_option maxRecDepth 20000','set_option maxHeartbeats 0',
           f'private abbrev measure := lowerCount 111 {k}',
           'private abbrev join (x y : Nat) := x ||| y',
           'private theorem chain {target : Nat} {row : List Nat} {rest : List (List Nat)}',
           '    {front next : List (Nat × Nat)} {later : List (List (Nat × Nat))}',
           '    (ok : front.all (checkedCell join measure target rest.length row next) = true)',
           '    (tail : verifyLayers join measure target rest next later=true) :',
           '    verifyLayers join measure target (row::rest) front (next::later) = true :=',
           '  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩','']
    chunks = []
    for i, state in enumerate(states):
        parts=[]
        for j in range(0,len(state),chunk_size):
            name=f'part{i}x{j//chunk_size}'
            parts.append(name)
            literal=', '.join(f'({need}, {bits})' for need,bits in state[j:j+chunk_size])
            out.append(f'private def {name} : List (Nat × Nat) := [{literal}]')
        chunks.append(parts)
        out.append(f'private def front{i} : List (Nat × Nat) := '+(' ++ '.join(parts) if parts else '[]'))
    out += [f'private def rows{n} : List (List Nat) := []',f'private def layers{n} : List (List (Nat × Nat)) := []']
    for i in range(n-1,-1,-1):
        out += [f'private def rows{i} := PhaseTable.row{primes[i]} :: rows{i+1}',
                f'private def layers{i} := front{i+1} :: layers{i+1}']
    out += [f'private theorem suffix{n} : verifyLayers join measure {k} rows{n} front{n} layers{n} = true := by decide +kernel']
    for i in range(n-1,-1,-1):
        p=primes[i]
        pred=f'check{i}'
        out += [f'private def {pred} : Nat × Nat → Bool := checkedCell join measure {k} {n-1-i} PhaseTable.row{p} front{i+1}']
        for part in chunks[i]:
            out.append(f'private theorem ok{part} : {part}.all {pred} = true := by decide +kernel')
        out.append(f'private theorem ok{i} : front{i}.all {pred} = true := by')
        if not chunks[i]:
            out.append('  rfl')
        elif len(chunks[i])==1:
            out.append(f'  exact ok{chunks[i][0]}')
        else:
            out.append(f'  simp only [front{i}, List.all_append, '+', '.join('ok'+part for part in chunks[i])+', Bool.and_true]')
        out += [f'private theorem suffix{i} : verifyLayers join measure {k} rows{i} front{i} layers{i} = true :=',
                f'  chain ok{i} suffix{i+1}']
    out += [f'theorem phase_bound : passes (· ||| ·) (size 111) {k} (PhaseTable.primes.map (allowed 111)) {k} 0=true := by',
            '  rw [PhaseTable.exact_rows]',
            f'  exact passes_mono _ _ _ (lowerCount_le 111 {k}) _ _ _ _',
            f'    (verifyLayers_implies_passes _ _ _ _ _ _ suffix0 ({k},0) (by simp [front0,part0x0]))',
            '#print axioms phase_bound',f'end PrimeWidth.Replay{k}','']
    return '\n'.join(out)


def tree(xs):
    if not xs:
        return '.empty'
    mid=len(xs)//2
    a,b=xs[mid]
    return f'(.node {tree(xs[:mid])} ({a}, {b}) {tree(xs[mid+1:])})'

def emit_tree(data,k):
    text=emit_chunks(data,k).replace('import FastCount','import FastCount\nimport FastTree')
    layers=[[(k,0)]]+[
        [(int(h,16)&31,int(h,16)>>5) for h in layer]
        for layer in data['layers'][k]]
    primes=data['primes']
    for i,p in enumerate(primes):
        # Sorting changes neither the frontier seen by the DAG nor any edge.
        # Both emitters use this numeric order, so in-order membership is definitional.
        entries=layers[i+1]
        if entries != sorted(entries,key=lambda ab:(ab[1],ab[0])):
            raise ValueError('noncanonical frontier order')
        needle=f'private def check{i} : Nat × Nat → Bool := checkedCell join measure {k} {16-i} PhaseTable.row{p} front{i+1}'
        update=[f'private def tree{i+1} : FastTree.Tree := '+tree(entries),
                f'private theorem tree{i+1}_cells : tree{i+1}.cells = front{i+1} := by rfl',
                f'private def check{i} : Nat × Nat → Bool := FastTree.cell join measure {k} {16-i} PhaseTable.row{p} tree{i+1}']
        assert needle in text
        text=text.replace(needle,'\n'.join(update))
        line=f'  chain ok{i} suffix{i+1}'
        new=f'''  chain (List.all_eq_true.mpr (fun c hc =>
    FastTree.cell_sound _ _ _ _ _ _ _ tree{i+1}_cells c (List.all_eq_true.mp ok{i} c hc))) suffix{i+1}'''
        assert line in text
        text=text.replace(line,new)
    return text


def geom(cert,k):
    original=emit_tree(cert,k)
    start=original.index(f'theorem phase_bound :')
    tail=f'''theorem numeric_bound : passes (· ||| ·) (NarrowData.lowerCount 111 {k}) {k} NarrowData.table {k} 0 = true :=
  verifyLayers_implies_passes _ _ _ _ _ _ suffix0 ({k},0) (by simp [front0,part0x0])
#print axioms numeric_bound
end PrimeWidth.NumericReplay{k}
'''
    src=(original[:start]+tail).replace('import FastCount\n','').replace('import PhaseTable','import NarrowData').replace('open PrimeWidth.Hall PrimeWidth.BitSlots PrimeWidth.FastCount','open PrimeWidth.Hall PrimeWidth.NarrowData').replace('PhaseTable.row','NarrowData.row').replace('namespace PrimeWidth.Replay','namespace PrimeWidth.NumericReplay')
    return src.replace('import NarrowData','import NarrowGeom')


def split(src, out):
    k = int(re.search(r'namespace PrimeWidth.NumericReplay(\d+)', src)[1])
    namespace = f'PrimeWidth.NumericReplay{k}'
    declarations = {}
    chunks = re.split(r'(?m)^(?=(?:private )?(?:abbrev|def|theorem) )', src)
    for chunk in chunks[1:]:
        match = re.match(r'(?:private )?(?:abbrev|def|theorem) (\w+)', chunk)
        assert match
        declarations[match[1]] = chunk.split('#print axioms')[0].strip().removeprefix('private ')
    created = []
    def write(name, imports, keys, marker=None):
        contents = ['prelude', *[f'import {imp}' for imp in imports], f'namespace {namespace}',
                    'open PrimeWidth.Hall PrimeWidth.NarrowData', 'set_option maxRecDepth 20000',
                    'set_option maxHeartbeats 0', *[declarations[name] for name in keys]]
        if marker:
            contents.append(f'#print axioms {marker}')
        contents.append(f'end {namespace}')
        (out/f'{name}.lean').write_text('\n\n'.join(contents)+'\n')
        created.append(name)
    prefix = f'L{k}'
    write(prefix+'Base',['FastTree','NarrowGeom'],['measure','join','chain'])
    for i in range(18):
        parts = [n for n in declarations if re.fullmatch(fr'part{i}x\d+',n)]
        tree = [f'tree{i}',f'tree{i}_cells'] if i else []
        write(f'{prefix}Data{i}',[prefix+'Base'],parts+[f'front{i}']+tree)
    for i in range(17):
        proofs = [n for n in declarations if re.fullmatch(fr'okpart{i}x\d+',n)]
        write(f'{prefix}Step{i}', [f'{prefix}Data{i}', f'{prefix}Data{i+1}'],
              [f'check{i}']+proofs+[f'ok{i}'],f'ok{i}')
    tail = [n for i in range(17,-1,-1) for n in (f'rows{i}',f'layers{i}')]
    suffix = [f'suffix{i}' for i in range(17,-1,-1)]
    write(f'{prefix}Final', [f'{prefix}Step{i}' for i in range(17)],
          tail+suffix+['numeric_bound'],'numeric_bound')
    if set(k for k in declarations if k.startswith('okpart'))==set():
        raise ValueError('No concrete proof chunks were found')
    return created



def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('output_directory',type=Path)
    parser.add_argument('--cardinality',type=int,choices=range(4,10),default=4)
    options=parser.parse_args()
    raw=options.certificate.read_bytes()
    expected='e9f006a767cc2c1e610704d915c45180f7ba4f99fca3c87065eb6963f67aeff6'
    if hashlib.sha256(raw).hexdigest()!=expected:
        raise ValueError('certificate digest differs from the independently checked threshold-111 DAG')
    options.output_directory.mkdir(parents=True,exist_ok=True)
    modules=split(geom(json.loads(raw),options.cardinality),options.output_directory)
    for module in modules:
        p=options.output_directory/(module+'.lean')
        print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)

if __name__=='__main__':
    main()

