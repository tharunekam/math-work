"""Compare every emitted H3 packet against its archived state graph and replay the finite search."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parents[1] / "green14_h3_direct"
submitted = next((root / "proofs").glob("*.lean")).read_text()
manifest = json.loads((root / "inputs/manifest.json").read_text())
reference = (root / "inputs/11181.lean").read_text()
B = 218
point = [1 << (4*p) for p in range(2*B)]
mask = sum(point[:B])
bit_positions = lambda x: [] if x == 0 else [((x & -x).bit_length()-1)//4] + bit_positions(x & (x-1))
param = lambda name: int(re.search(r"private def "+name+r" : Nat := (0x[0-9a-f]+)", reference)[1], 16)
rails, kernel, decode, blank = (param(name) for name in ["rails","kernel","decode","blankMask"])
# Independent row catalogue and convolution taps for each admissible spacing and row.
all_rows = {(a,d):sum(point[a+t*d] for t in range(15)) for d in range(1,16) for a in range(B-14*d)}
assert rails == sum(1 << (4*((d-1)*B+a+14*d)) for a,d in all_rows)
assert kernel == sum(1 << (4*((d-1)*B+t*d)) for d in range(1,16) for t in range(15))
assert blank == mask - sum(point[i] for i in [109,110,111])
assert all((decode >> (12*((1 << (4*i))%6547))) & 4095 == i
           for i in set(range(B)) | {(d-1)*B+a+14*d for a,d in all_rows})
first_index = lambda x: ((x & -x).bit_length()-1)//4 if x else decode & 4095

def pick(s, p):
    c,m,ref,twice,even,odd=s
    avoid=((ref << (8*p)) >> (4*(B-1))) | (twice >> (4*p)) | ((odd if p%2 else even) << (4*((p+1)//2)))
    return (c & ~avoid | point[p], m | (kernel << (4*p)) & rails, ref | point[B-1-p],
            twice | point[2*p], even if p%2 else even | point[p//2], odd | point[p//2] if p%2 else odd)

def erase(s,p):
    return (s[0] & ~point[p], *s[1:])

def assert_mathematical_state(s, reds, blues):
    # Exclude all third vertices of AP3 determined by two red vertices and all fixed blues.
    allowed = set(range(B)) - set(blues)
    for a in reds:
        for b in reds:
            if a>=b: continue
            allowed.discard(2*b-a)
            allowed.discard(2*a-b)
            if (b-a)%2==0: allowed.discard((a+b)//2)
    # The archived choose operation reinstates its chosen point. On inconsistent paths
    # distinct forbidden red points may remain or disappear; check exact masks only for
    # AP-free, consistently colored paths.
    if set(reds)<=allowed and not set(reds)&set(blues):
        assert s[0] == sum(point[i] for i in allowed)
    assert s[1] == sum(1 << (4*((d-1)*B+a+14*d)) for (a,d),row in all_rows.items()
                       if any(row & point[p] for p in reds))

def parse_original(text):
    states = {int(i):e for i,e in re.findall(r"^private def s(\d+) : State := (.*)$",text,re.M)}
    original={}
    for i,expr in re.findall(r"^private def c(\d+) : Closed s\1 :=\s*\n  ([^\n]+)",text,re.M):
        i=int(i)
        patterns=[("terminal",r"check_sound 218 s"+str(i)+r" (\d+) \(by decide \+kernel\)",1),
                  ("branch",r"splitClosed s"+str(i)+r" (\d+) c(\d+) c(\d+)",1),
                  ("forced",r"forceClosed s"+str(i)+r" (\d+) (\d+) (\d+) \(by decide \+kernel\) c(\d+)",3),
                  ("conflict",r"conflictClosed s"+str(i)+r" (\d+) (\d+) \(by decide \+kernel\)",2)]
        for tag,pattern,nargs in patterns:
            found=re.fullmatch(pattern,expr)
            if found:
                args=tuple(map(int,found.groups()))
                original[i]=(tag,args[:nargs],args[nargs:])
                break
        else: raise ValueError(expr)
    assert original.keys()==states.keys()
    return original,states

def parse_packet(expression):
    tokens=re.findall(r"[()]|\.\w+|\d+",expression)
    assert "".join(tokens)==re.sub(r"\s+","",expression)
    it=iter(tokens)
    def parse():
        assert next(it)=="("
        tag=next(it)[1:]
        nargs,nchild={"terminal":(1,0),"forced":(3,1),"branch":(1,2),"conflict":(2,0)}[tag]
        args=tuple(int(next(it)) for _ in range(nargs))
        children=tuple(parse() for _ in range(nchild))
        assert next(it)==")"
        return tag,args,children
    result=parse()
    assert next(it,None) is None
    return result

def audit(row):
    buf=(root / 'inputs' / (str(row['seq'])+'.lean')).read_bytes()
    assert hashlib.sha256(buf).hexdigest()==row['sha256']
    orig=buf.decode()
    heap=int(re.search(r"^namespace OMA.W315Gap112Heap(\d+)$",orig,re.M)[1])
    scope=submitted.split("\nnamespace Heap"+str(heap)+"\n")[1].split("\nend Heap"+str(heap)+"\n")[0]
    original,states=parse_original(orig)
    packets={int(i):parse_packet(expr) for i,expr in re.findall(r"^private def packet(\d+) : Certificate :=\s*\n(.*?)\n\n",scope,re.M|re.S)}
    anchors={int(i):expr for i,expr in re.findall(r"^private theorem c(\d+) : Closed s\1 :=\s*\n  ([^\n]+)",scope,re.M)}
    keptstates={int(i):expr for i,expr in re.findall(r"^private def s(\d+) : State := ([^\n]+)",scope,re.M)}
    assert keptstates.keys()==anchors.keys() and all(states[i]==v for i,v in keptstates.items())
    nonpacked={i:x for i,x in anchors.items() if i not in packets}
    for i,expr in nonpacked.items():
        assert "private def c%d : Closed s%d :=\n  %s" % (i,i,expr) in orig
    for i in packets:
        assert anchors[i]==f"validates_sound (check 218) (check_sound 218) packet{i} s{i} (by decide +kernel)"
    assert orig.split("private def obstructionFor",1)[1].split("end OMA.W315Gap112Heap")[0].strip() == scope.split("private def obstructionFor",1)[1].strip()
    for a,b in [("private def splitHint","private def splitClosed"),("private def prefix0","private def s0")]:
        orig_section=orig.split(a,1)[1].split(b,1)[0].strip()
        assert orig_section in scope
    hint={}
    for lo,hi,bits in re.findall(r"if (\d+) ≤ i ∧ i < (\d+) then \((0x[0-9a-f]+) >>>",orig):
        lo,hi,n=int(lo),int(hi),int(bits,16)
        for i in range(lo,hi):
            if i<131072: hint[i]=(n>>(8*(i-lo)))&255
    stats=Counter(); seen=set(); maxdepth=0
    def bounded(s,i,used=0):
        nonlocal maxdepth
        maxdepth=max(maxdepth,used)
        assert used<218
        stats['bounded_states']+=1
        # Select the earliest live row with the minimum four-bit population.
        prod=s[0]*kernel; eligible=rails & ~s[1]
        for k in (3,2,1,0):
            best=eligible & ~(prod >> k)
            if best: eligible=best
        index=first_index(eligible)
        d=index//B+1; a=max(0,index%B-14*d)
        left=s[0] & all_rows.get((a,d),0)
        if (a,d) in all_rows:
            if not left:
                stats['bounded_conflicts']+=1
                return
            if left & (left-1)==0:
                p=first_index(left)
                assert 0<=p<B and left==point[p]
                stats['bounded_forces']+=1
                return bounded(pick(s,p),i,used+1)
        p=hint.get(i,0)-1
        if p<0: p=first_index(left)
        assert 0<=p<B
        stats['bounded_branches']+=1
        bounded(pick(s,p),2*i+1,used+1)
        bounded(erase(s,p),2*i+2,used+1)
    s=(blank,0,0,0,0,0); reds=[108,112,217]; blues=[109,110,111]
    for p in reds:s=pick(s,p)
    for op,p in re.findall(r"^private def prefix\d+ : State := (choose|erase) prefix\d+ (\d+)$",orig,re.M):
        p=int(p); s=pick(s,p) if op=='choose' else erase(s,p)
        (reds if op=='choose' else blues).append(p)
    assert_mathematical_state(s,reds,blues)
    def walk(i,s,packet=None):
        assert i not in seen; seen.add(i)
        tag,args,children=original[i]
        if packet is None:
            assert i in anchors
            packet=packets.get(i)
        if packet is not None:
            ct,ca,pchildren=packet; assert (ct,ca)==(tag,args) and len(pchildren)==len(children)
        else:pchildren=(None,)*len(children)
        stats['explicit_'+tag]+=1
        if tag=='terminal':
            return bounded(s,args[0])
        if tag=='branch':
            p,=args
            assert states[children[0]]==f"choose s{i} {p}" and states[children[1]]==f"erase s{i} {p}"
            walk(children[0],pick(s,p),pchildren[0]); walk(children[1],erase(s,p),pchildren[1])
        else:
            a,d=args[:2]; assert (a,d) in all_rows
            left=all_rows[a,d] & s[0]
            if tag=='forced':
                p=args[2]; assert left==point[p] and states[children[0]]==f"choose s{i} {p}"
                walk(children[0],pick(s,p),pchildren[0])
            else:assert left==0
    walk(0,s)
    assert seen==set(original)
    return {'seq':row['seq'],'heap':heap,'source_sha256':row['sha256'],'root_subproblem':row['target'],
            'original_state_nodes':len(seen),'packed_subtrees':len(packets),'max_bounded_depth':maxdepth,**stats}

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    leaves=[r for r in manifest if r['path'].startswith('proofs/')]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results=list(ex.map(audit,leaves))
    Path(__file__).with_name('numeric-replay.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps([{k:r[k] for k in ['seq','original_state_nodes','bounded_states','max_bounded_depth']} for r in results]))
