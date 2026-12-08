"""Check every submitted numeric block in Lean core without waiting for Mathlib."""
from pathlib import Path
import argparse
from generate_checks import split_signature

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,required=True);a=p.parse_args();d=a.directory
    source=(d/'CheckedWitnesses.lean').read_text()
    labels=[]
    for short,stop,size,count in [('o','ordinaryCount',64,171),('w','1001',8,126)]:
        for start in range(0,count,16):
            end=min(count,start+16);stem=f'CertRange{short.upper()}{start:03}';labels.append(stem)
            lines=['import ChunkKernel','import PackedCountsCore','',f'namespace {stem}',
                   'open PartitionPrimeData A239207Counts','']
            if short=='w':
                lines+=['private def targetOK (n : Nat) : Bool :=',
                        '  if n < 2 then true else witnessOK pValue qValue n','']
            fn='ordinaryOK' if short=='o' else 'targetOK'
            lines += [f'private def {short}Block (b : Nat) := checkBlock {fn} {stop} {size} b', *split_signature(short,fn,stop,size),'']
            for b in range(start,end):
                th=f'private theorem {short}{b} : {short}Block {b} = true := by apply {short}Split <;> decide +kernel'
                assert th in source
                lines+=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',th,
                        f'theorem export{b} : {short}Block {b} = true := {short}{b}']
            lines+=[f'end {stem}','']
            (d/(stem+'.lean')).write_text('\n'.join(lines))
    q=d/'native-queue'
    for i,label in enumerate(labels):
        (q/f'highmem-zz-full-{i:02}.request').write_text(label+'\n')

if __name__=='__main__':main()
