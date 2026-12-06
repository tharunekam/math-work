"""Serialize several bounded blocks of ordinary kernel computations in one natural."""
from pack_fixture import code

def lean(rounds):
    number=len(rounds)-1
    rs=' '.join(map(str,rounds))
    return f'''
private def packet : Nat → Nat → (Nat × Nat) → Bool × Nat
  | 0, tape, _ => (false, tape)
  | fuel + 1, tape, s =>
    match tape.testBit 0 with
    | true =>
      let p := Nat.land (Nat.shiftRight tape 1) 255
      let mark := Nat.shiftLeft 1 p
      let left := packet fuel (Nat.shiftRight tape 9) (Nat.lor s.1 mark, s.2)
      let right := packet fuel left.2 (s.1, Nat.lor s.2 mark)
      (left.1 && right.1, right.2)
    | false =>
      let g := Nat.land (Nat.shiftRight tape 1) 7
      let h := Nat.land (Nat.shiftRight tape 4) 31
      let width := Nat.land (Nat.shiftRight tape 9) 2047
      let x := Nat.shiftRight tape 20
      let c := Nat.land x (Nat.shiftLeft 1 width - 1)
      (reject{number} 218 g {rs} h c s, Nat.shiftRight x width)

private theorem packet_sound (fuel tape : Nat) (s : Nat × Nat)
    (ok : (packet fuel tape s).1 = true) : ClosedState 218 s := by
  induction fuel generalizing tape s with
  | zero => simp [packet] at ok
  | succ fuel ih =>
    cases htag : tape.testBit 0 with
    | false =>
      simp only [packet, htag] at ok
      exact reject{number}_sound (by decide) ok
    | true =>
      simp only [packet, htag] at ok
      have pair := Bool.and_eq_true_iff.mp ok
      exact br _ (ih _ _ pair.1) (ih _ _ pair.2)

private lemma chunk (fuel tape : Nat) {{s : Nat × Nat}}
    (ok : (packet fuel tape s).1 = true := by decide +kernel) : ClosedState 218 s :=
  packet_sound fuel tape s ok
'''
def render_chunk(root):
    if root.size<=128:
        n,_=code(root);width=n.bit_length();height=root.height;g=(root.size-1).bit_length()
        assert g<8 and height<32 and width<2048 and not root.long
        return (g<<1)+(height<<4)+(width<<9)+(n<<20),20+width,1,1
    a,aw,af,ac=render_chunk(root.left);b,bw,bf,bc=render_chunk(root.right)
    return (1+(root.p<<1)+(a<<9)+(b<<(9+aw)),9+aw+bw,1+max(af,bf),ac+bc)

def audit(n,fuel):
    assert fuel>0
    if n&1:
        p=(n>>1)&255;assert p<218
        l,x=audit(n>>9,fuel-1);r,y=audit(x,fuel-1)
        return bytes([p])+l+r,y
    g=(n>>1)&7;h=(n>>4)&31;width=(n>>9)&2047;v=(n>>20)&((1<<width)-1)
    def unpack(k,y):
        if not y&1:return bytes([255]),y>>1,1
        assert k>0;p=(y>>1)&255;assert p<218
        a,y,al=unpack(k-1,y>>9);b,y,bl=unpack(k-1,y)
        return bytes([p])+a+b,y,al+bl
    tree,unused,count=unpack(h,v);assert not unused and count<=1<<g
    return tree,n>>(20+width)

def render(root):
    parts=[];expected=[];stats=dict(leaves=root.size,slow_blocks=0,blocks=0,chunks=0)
    def recurse(n):
        if n.size>1024:
            parts.append(f'(br {n.p}\n');expected.append(bytes([n.p]))
            recurse(n.left);parts.append('\n');recurse(n.right);parts.append(')');return
        val,w,f,b=render_chunk(n);decoded,tail=audit(val,f);assert not tail
        expected.append(decoded);stats['blocks']+=b;stats['chunks']+=1;parts.append(f'(chunk {f} {hex(val)})')
    recurse(root)
    return ''.join(parts),stats,b''.join(expected)
