"""Emit small Lean checks for each phase of the nine-burst clock."""
from pathlib import Path
from argparse import ArgumentParser
import json
from hashlib import sha256

base=Path(__file__).resolve().parent
parser=ArgumentParser(description=__doc__)
parser.add_argument('--input',type=Path,default=base/'mixed-tables.json')
parser.add_argument('--output',type=Path,default=base.parent/'native-lean/mixed')
args=parser.parse_args()
data=json.loads(args.input.read_bytes())
out=args.output
out.mkdir(exist_ok=True)
phases=data['phases'];width=data['width'];M=1<<width
bits=[];starts=[];ends=[]
for w in data['words']:
    starts.append(len(bits));bits.extend(int(c) for c in w+'0'*data['minimum_white_gap']);ends.append(len(bits)-1)
assert len(bits)==phases
manifest={}
def emit(module,text):
    p=out/(module+'.lean');raw=(text.rstrip()+'\n').encode();p.write_bytes(raw)
    manifest[module]={'sha256':sha256(raw).hexdigest(),'bytes':len(raw)}
def lookup(name,values):
    return 'private def '+name+' : Nat → Nat\n'+''.join(f'  | {i} => {hex(v)}\n' for i,v in enumerate(values))+'  | _ => 0\n'
def table(key):
    size=data[key+'_bits'];packed=int(data[key+'_hex'],16);mask=(1<<(M*size))-1
    return [(packed>>(M*size*i))&mask for i in range(phases)]
namespace='W51.MixedBurstGate';prefix=f'namespace {namespace}\nopen W51.Word13\n'
d='import W51Word13Certificate\n\n'+prefix
d+='\n/-- The nine legal bursts each retain their phase throughout an arbitrary extra white wait. -/\n'
d+=f'def emitBit (i : Nat) : Bool := ({hex(sum(1<<i for i,b in enumerate(bits) if b))}:Nat).testBit i\n'
d+=f'def atEnd (i : Nat) : Bool := ({hex(sum(1<<i for i in ends))}:Nat).testBit i\n'
d+=lookup('beginBurst',starts)
d+='''def nextPhase (i choice : Nat) : Nat :=
  if atEnd i then (if choice=9 then i else beginBurst choice) else i+1

def encode8 (a b c d e f g h : Bool) : Nat := encode a b c d e f+64*g.toNat+128*h.toNat
def step8 (w z : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| w.toNat) ^^^ (x ||| ((x >>> 1) ||| (z.toNat <<< 7)))) &&& 255

theorem bound8 : ∀ a b c d e f g h : Bool, encode8 a b c d e f g h<256 := by decide +kernel
theorem first8 : ∀ a b c d e f g h : Bool, (encode8 a b c d e f g h).testBit 0=a := by decide +kernel
theorem update8 : ∀ w a b c d e f g h z : Bool,
    encode8 (xor w (a||b)) (xor a (b||c)) (xor b (c||d)) (xor c (d||e))
      (xor d (e||f)) (xor e (f||g)) (xor f (g||h)) (xor g (h||z)) =
    step8 w z (encode8 a b c d e f g h) := by decide +kernel

'''
d+=lookup('rankRow',table('rank'))+lookup('classRow',table('class'))
d+=lookup('lookupPattern',[int(v,16) for v in data['patterns']])
d+='''def rank (i x : Nat) : Nat := (rankRow i >>> (7*x))%128
def kind (i x : Nat) : Nat := (classRow i >>> (3*x))%8
def pattern (k : Nat) : Nat := lookupPattern k
def gate (i x : Nat) : Bool := emitBit i || x.testBit 0

def Good (i j x : Nat) (z : Bool) : Prop :=
  let y := step8 (emitBit i) z x
  rank j y<rank i x ∨ (rank j y=rank i x ∧ kind j y=kind i x ∧ kind i x<4 ∧
    gate i x=(pattern (kind i x)).testBit i)

instance (i j x : Nat) (z : Bool) : Decidable (Good i j x z) := by unfold Good; infer_instance

#print axioms update8
'''
prev='W51MixedGate';emit(prev,d+'end '+namespace)
chunks=[]
chunk=[];work=0
for i in range(phases):
    pieces=[(i,q) for q in range(10)] if i in ends else [(i,None)]
    for part in pieces:
        if work==4:
            chunks.append(chunk);chunk=[];work=0
        chunk.append(part);work+=1
if chunk:chunks.append(chunk)
for group,chunk in enumerate(chunks,1):
    name=f'W51MixedChecks{group:02d}';d=f'import {prev}\n\n'+prefix
    for i,q in chunk:
        target=i+1 if q is None else i if q==9 else starts[q]
        tag=f'p{i}' if q is None else f'p{i}c{q}'
        d+='set_option maxRecDepth 10000 in\nset_option maxHeartbeats 24000000 in\n'
        d+=f'theorem {tag} : ∀ (x : Fin 256) (z : Bool), Good {i} {target} x.val z := by decide +kernel\n\n'
    d+=f'#print axioms {tag}\nend {namespace}';emit(name,d);prev=name
outtext=f'import {prev}\n\n'+prefix
for i in range(phases):
    bound='hq' if i in ends else '_hq'
    outtext+=f'private theorem row{i} (q : Nat) ({bound} : q<10) (x : Fin 256) (z : Bool) : Good {i} (nextPhase {i} q) x.val z := by\n'
    if i not in ends:
        outtext+=f'  have stop : atEnd {i}=false := by decide\n  simp only [nextPhase,stop,Bool.false_eq_true,if_false]\n  exact p{i} x z\n\n'
    else:
        for q in range(9):
            outtext+=f'  by_cases c{q} : q={q}\n  · subst q\n    exact p{i}c{q} x z\n'
        outtext+=f'  obtain rfl : q=9 := by omega\n  exact p{i}c9 x z\n\n'
outtext+='set_option maxRecDepth 16000 in\n'
outtext+='theorem checked (i : Nat) (hi : i<123) (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good i (nextPhase i q) x.val z := by\n'
outtext+='  match i with\n'
for i in range(phases):outtext+=f'  | {i} => exact row{i} q hq x z\n'
outtext+='  | n+123 => omega\n\n#print axioms checked\nend '+namespace
emit('W51MixedCertificate',outtext)
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(len(chunks),len(manifest),sum(v['bytes'] for v in manifest.values()))
