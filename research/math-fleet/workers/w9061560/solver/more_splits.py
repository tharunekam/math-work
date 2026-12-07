"""Extend the previously proved three multiplicative lanes splits by identical checked steps."""
import re

def additional_splits(support, depth):
    if depth==3:
        return support
    assert 4<=depth<=8
    lo=support.index('def reject3 (')
    hi=support.index('lemma branch {',lo)
    p=support[lo:hi]
    p=p.replace('reject3',f'reject{depth}')
    p=p.replace('r0 r1 r2 r3', ' '.join('r'+str(i) for i in range(depth+1)))
    def lines_at(start,end):
        return p[p.index(start):p.index(end,p.index(start))]
    def advance_piece(j):
        return (
          f'    let M{j} := tiles (Nat.add g {j}) (low N)\n'
          f'    let s{j} := advance M{j} r{j} (splitLanes (Nat.add g {j-1}) M{j-1} s{j-1})\n'
        )
    s3='    let clashes := Nat.land (Nat.land s3.1 s3.2) M3'
    p=p.replace(s3,''.join(advance_piece(j) for j in range(4,depth+1)) + s3.replace('3',str(depth)),1)
    active='    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3'
    p=p.replace(active,''.join(f'    let off{j-1} := Nat.shiftLeft 512 (Nat.add g {j-1})\n    let active{j} := Nat.lor active{j-1} (Nat.shiftLeft active{j-1} off{j-1})\n' for j in range(4,depth+1)) + active.replace('active3',f'active{depth}'),1)
    match="  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩\n"
    new=[]
    for i in range(3,depth):
        j=i+1
        new.extend([f"  rcases hs{i} with ⟨fr{i}', fb{i}', hm{i}r, hm{i}b, hl{i}r, hl{i}b⟩\n",
            f'  obtain ⟨j{j}, hj{j}_eq, hj{j}g, hs{j}_init⟩ :=\n',
            f"    splitLanes_sound hN hj{i}g ⟨fr{i}', fb{i}', hm{i}r, hm{i}b, hl{i}r, hl{i}b⟩ hm{i}r hm{i}b hl{i}r hl{i}b\n",
            f'  let s{j} := advance (tiles (g + {j}) (low N)) r{j} (splitLanes (g + {i}) (tiles (g + {i}) (low N)) s{i})\n',
            f'  have hs{j} : StateOk N (g + {j}) j{j} c s{j} := advance_sound hN hj{j}g hn r{j} _ hs{j}_init\n'])
    p=p.replace(match,''.join(new)+match.replace('3',str(depth)),1)
    p=p.replace('  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))',f'  let clashes := Nat.land (Nat.land s{depth}.1 s{depth}.2) (tiles (g + {depth}) (low N))')
    extra=''.join(f'  let active{j} := Nat.lor active{j-1} (Nat.shiftLeft active{j-1} (Nat.shiftLeft 512 (g + {j-1})))\n' for j in range(4,depth+1))
    p=p.replace('  have ha0 :',extra+'  have ha0 :',1)
    extra=''.join(f'  have ha{j} : Bit active{j} (512 * j{j}) := by\n    dsimp only [active{j}]; rw [tiles_shift_eq]; exact active_step hj{j}_eq ha{j-1}\n' for j in range(4,depth+1))
    i=p.index('  have heq : Nat.land (diffuse 9 clashes) active3')
    last=p[i:]
    for tok in ['active3','j3','ha3',"fr3'","fb3'",'g + 3']:
        last=last.replace(tok,tok.replace('3',str(depth)))
    p=p[:i]+extra+last
    tail = support[hi:]
    start = tail.index('lemma chk (')
    end = tail.index('lemma br {', start)
    obsolete = tail[start:end]
    assert obsolete.count('reject3') == 2 and tail[end:].count('reject3') == 0
    return support[:lo] + p + tail[:start] + tail[end:]
