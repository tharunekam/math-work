"""Join independently kernel-checked numeric blocks into the quantified finite arithmetic result."""
from pathlib import Path
import math

def main():
    d=Path(__file__).resolve().parent
    modules=[]
    for tag,count in [('O',171),('W',126)]:
        modules += [f'CertRange{tag}{i:03}' for i in range(0,count,16)]
    lines=['import PrimeCertificateScalarSound']+['import '+m for m in modules]
    lines+=['','namespace PartitionPrimeNative','open PartitionPrimeCertificate PartitionPrimeData A239207Counts','']
    for tag,fn,stop,size,total in [('O','ordinaryOK','ordinaryCount',64,171),('W','targetOK','1001',8,126)]:
        if tag=='W':lines+=['private def targetOK (n : Nat) : Bool := if n < 2 then true else witnessOK pValue qValue n','']
        short=tag.lower()
        lines += [f'private def {short}Block (b : Nat) := checkBlock {fn} {stop} {size} b',
                  f'private theorem {short}Routing : ∀ b, b ≤ {total-1} → {short}Block b = true']
        for b in range(total):lines.append(f'  | {b}, _ => CertRange{tag}{b//16*16:03}.export{b}')
        lines += [f'  | b+{total}, h => by omega','']
    lines+=['private theorem everyFactor (i : Nat) : ByDivisors (primeValue i) := by',
            '  apply primeValues coreLucas _ i',
            '  exact checkBlock_sound ordinaryOK ordinaryCount 64 (by decide) oRouting','',
            '/-- All 999 values have an actual prime witness, expressed by the usual divisor criterion. -/',
            'theorem all999 (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :',
            '    ∃ k, 0 < k ∧ k ≤ n ∧ ByDivisors (k*pValue n*qValue n*(pValue n-qValue n)-1) := by',
            '  have res := checkBlock_sound targetOK 1001 8 (by decide) wRouting n (by omega)',
            '  have skip : ¬n<2 := by omega',
            '  exact witness_from_checks _ _ _ plusByDivisors everyFactor (by simpa [targetOK,skip] using res)','',
            'end PartitionPrimeNative','']
    (d/'NativeAll999.lean').write_text('\n'.join(lines))
    # Check branch indexing and the final proof glue immediately using the block
    # propositions as explicit lemma parameters in a separate, non-submission file.
    start=lines.index('namespace PartitionPrimeNative')
    excerpt=lines[start:];new=[]
    for l in excerpt:
        if l.startswith('private theorem oRouting'):
            new+=['private theorem oRouting (he : ∀ b, oBlock b = true) : ∀ b, b ≤ 170 → oBlock b = true']
        elif l.startswith('private theorem wRouting'):
            new+=['private theorem wRouting (he : ∀ b, wBlock b = true) : ∀ b, b ≤ 125 → wBlock b = true']
        elif '=> CertRange' in l:
            b=l.strip().split(',')[0][2:]
            new.append(l.split('=>')[0]+'=> he '+b)
        elif l.startswith('private theorem everyFactor'):
            new.append(l.replace('(i : Nat)','(h : ∀ b, oBlock b = true) (i : Nat)'))
        elif l.startswith('theorem all999'):
            new.append(l.replace('(n : Nat)','(ho : ∀ b, oBlock b = true) (hw : ∀ b, wBlock b = true) (n : Nat)'))
        else:new.append(l.replace(') oRouting',') (oRouting h)').replace(') wRouting n',') (wRouting hw) n').replace('plusByDivisors everyFactor','plusByDivisors (everyFactor ho)'))
    (d/'RoutingControl.lean').write_text('import PrimeCertificateScalarSound\nimport PackedCountsCore\nimport ChunkKernel\n\n'+'\n'.join(new))

if __name__=='__main__':main()
