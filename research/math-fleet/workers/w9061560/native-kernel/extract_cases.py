"""Extract unchanged executable definitions and concrete certificate leaves to a core Lean test."""
from pathlib import Path
import re,json,hashlib

native=Path(__file__).resolve().parent
src=native.parent/'balanced-repaired'
declarations=['low','joinBits','tiles','shR1','shL1','force3','force15','two15At','gatherAcc','step','advance','diffuse','firstPerLane','pickMask','splitLanes','Block','leaf','collect','reject6','packet']
def defs(s):
    out=[]
    for name in declarations:
        m=re.search(rf'(?m)^(?:private )?(?:def|structure) {name}\b[^\n]*(?:\n(?:[ \t]+[^\n]*)?)*',s)
        assert m,name
        snippet=m[0].rstrip().replace('private def packet','def packet')
        out.append(snippet)
    return '\n\n'.join(out)
pattern=re.compile(r'\s*(?:\(br ([0-9]+)|\(chunk ([0-9]+) (0x[0-9a-f]+)\)|(\)))')
out=[]
reference=None
for path in sorted((src/'proofs').glob('*.lean')):
    s=path.read_text(); name=path.stem.split('.')[-1]
    code=defs(s)
    if reference is None:reference=code
    else:assert code==reference
    for idx,red,blue,part in re.findall(r'def red([0-9]+) : Nat := (0x[0-9a-f]+).*?def blue\1 : Nat := (0x[0-9a-f]+).*?private theorem closed\1 : ClosedState 218 \([^\n]+\) :=\s*(.*?)\s*private theorem goal\1\b',s,flags=re.S):
        pos=0
        def walk(r,b):
            global pos
            m=pattern.match(part,pos);assert m,(name,idx,pos)
            pos=m.end()
            if m[1]:
                cell=int(m[1]);walk(r|(1<<cell),b);walk(r,b|(1<<cell))
                end=pattern.match(part,pos);assert end and end[4];pos=end.end()
            else:
                assert m[2];out.append((name,int(idx),int(m[2]),m[3],hex(r),hex(b)))
        walk(int(red,16),int(blue,16))
        assert not part[pos:].strip()
code='prelude\nimport Init.Core\nimport Init.Data.Nat.Bitwise.Basic\n\nnamespace GreenCore\n\n'+reference+'\n\nend GreenCore\n'
(native/'Verifier.lean').write_text(code)
out.sort(key=lambda v:(len(v[3]),v[2],v[0],v[1]))
targets=[]
for role in ['H1','H2','H3','H4']:
    a=next(x for x in out if x[0]==role)
    role,idx,fuel,tape,r,b=a
    s=f'prelude\nimport Verifier\nnamespace GreenCore\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000 in\ntheorem concrete_{role} : (packet {fuel} {tape} ({r}, {b})).1 = true := rfl\n#print axioms concrete_{role}\nend GreenCore\n'
    (native/(role+'Probe.lean')).write_text(s)
    targets.append(dict(role=role,profile=idx,fuel=fuel,tape_hex_digits=len(tape)-2,source_probe_sha256=hashlib.sha256(s.encode()).hexdigest()))
terminal=[]
for role,idx,fuel,encoded,r,b in out:
    def parse(t,n,red,blue,trace):
        assert n>0
        if t&1:
            p=(t>>1)&255
            tail=parse(t>>9,n-1,red|(1<<p),blue,trace+[(p,'red')])
            return parse(tail,n-1,red,blue|(1<<p),trace+[(p,'blue')])
        g=(t>>1)&7;h=(t>>4)&31;width=(t>>9)&2047;c=(t>>20)&((1<<width)-1)
        terminal.append((g,width,h,role,idx,red,blue,c,encoded,trace))
        return t>>(20+width)
    assert not parse(int(encoded,16),fuel,int(r,16),int(b,16),[])
controls=[]
for role in ['H1','H2','H3','H4']:
    g,width,h,_,idx,r,b,c,encoded,trace=min((t for t in terminal if t[3]==role),key=lambda t:(t[0],t[1],t[2],len(t[-1])))
    name='terminal_'+role
    s=f'prelude\nimport Verifier\nnamespace GreenCore\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000 in\ntheorem {name} : reject6 218 {g} 4 2 2 2 2 2 7 {h} {hex(c)} ({hex(r)}, {hex(b)}) = true := rfl\n#print axioms {name}\nend GreenCore\n'
    (native/(role+'Terminal.lean')).write_text(s)
    controls.append(dict(role=role,profile=idx,g=g,coded_width=width,height=h,equality_sha256=hashlib.sha256(s.encode()).hexdigest(),tape_sha256=hashlib.sha256(encoded.encode()).hexdigest(),branch=trace))
(native/'terminal-extraction.json').write_text(json.dumps(dict(terminal_count=len(terminal),minimal_terminals=controls),indent=2)+'\n')
print('Smallest authentic terminal g values',[(r['role'],r['g']) for r in controls],flush=True)
(native/'extraction.json').write_text(json.dumps(dict(input_files={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((src/'proofs').glob('*.lean'))},all_packet_obligations=len(out),definitions=declarations,extracted_definition_sha256=hashlib.sha256(code.encode()).hexdigest(),probe=targets),indent=2)+'\n')
print(len(out),'real packet obligations; extracted four probes',[(x['role'],x['fuel'],x['tape_hex_digits']) for x in targets])
