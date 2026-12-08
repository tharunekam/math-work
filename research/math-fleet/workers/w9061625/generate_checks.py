"""Emit independently checkable kernel calls for each block and the final theorem."""
from pathlib import Path
import argparse

def split_signature(short,fn,stop,size):
    name=f'{short}Split'
    return [f'private theorem {name} {{b : Nat}} :',
            *[f'    checkBlock {fn} {stop} {size//8} (8*b+{i}) = true →' for i in range(8)],
            f'    {short}Block b = true := @coverEight {fn} {stop} {size//8} b (by decide)']

def blocks(short,fn,stop,size,limit_expr):
    count=(stop+size-1)//size
    lines=[f'private def {short}Block (b : Nat) := checkBlock {fn} {limit_expr} {size} b',
           *split_signature(short,fn,limit_expr,size),'']
    for b in range(count):
        lines.extend(['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in', f'private theorem {short}{b} : {short}Block {b} = true := by apply {short}Split <;> decide +kernel'])
    lines+=['',f'private theorem {short}Blocks : ∀ b, b ≤ {count-1} → {short}Block b = true']
    for b in range(count):lines.append(f'  | {b}, _ => {short}{b}')
    lines += [f'  | b+{count}, h => by omega','']
    return lines

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--ordinary',type=int,default=10908)
    ap.add_argument('--ordinary-block',type=int,default=64);ap.add_argument('--witness-block',type=int,default=8)
    ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
    lines=['import ProofDataFinal','','namespace PartitionPrimeData',
           'open PartitionPrimeCertificate','open A239207Counts','',
           '']
    lines+=blocks('o','ordinaryOK',a.ordinary,a.ordinary_block,'ordinaryCount')
    lines+=['private def targetOK (n : Nat) : Bool :=',
            '  if n < 2 then true else witnessOK pValue qValue n','']
    lines+=blocks('w','targetOK',1001,a.witness_block,'1001')
    lines+=['private theorem known_primes (j : Nat) : ByDivisors (primeValue j) := by',
            '  apply primeValues coreLucas _ j',
            f'  exact checkBlock_sound ordinaryOK ordinaryCount {a.ordinary_block} (by decide) oBlocks','',
            'theorem certified_witness (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :',
            '    ∃ k, 0 < k ∧ k ≤ n ∧ ByDivisors (expression pValue qValue n k) := by',
            f'  have hv := checkBlock_sound targetOK 1001 {a.witness_block} (by decide) wBlocks n (by omega)',
            '  have lo2 : ¬ n < 2 := by omega',
            '  exact witness_from_checks pValue qValue n plusByDivisors known_primes (by simpa [targetOK,lo2] using hv)','',
            'end PartitionPrimeData','',
            'theorem OMA.solution : OMA.R_oeis_a239207_R1.H1 := by',
            '  intro n lo hi',
            '  obtain ⟨hp,hq⟩ := A239207Counts.counts_correct n lo hi',
            '  obtain ⟨k,hk,hb,prime⟩ := PartitionPrimeData.certified_witness n lo hi',
            '  have hpw : (PartitionPrimeData.expression A239207Counts.pValue A239207Counts.qValue n k).Prime := Nat.prime_def.mpr prime',
            '  exact ⟨k,hk,hb,by simpa only [OMA.S_oeis_a239207.r,hp,hq,PartitionPrimeData.expression] using hpw⟩','']
    a.out.write_text('\n'.join(lines))
if __name__=='__main__':main()
