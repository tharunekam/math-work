"""Independently audit the H4 decoder, archived state graph, transfer and reduction assembly."""
from collections import Counter
from itertools import product
from pathlib import Path
import hashlib, json, re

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

folder=Path(__file__).resolve().parent
src=folder.parent/'green14_h4_direct'
proof=next((src/'proofs').glob('*.lean'))
text=proof.read_text()
rows=json.loads((src/'inputs/manifest.json').read_text())
archive=json.loads((folder/'raw-archived-verdicts.json').read_text())
digest=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
norm=lambda s:' '.join(s.split())
ns=lambda k:'OMA.R_'+k.replace('.','_')
target=proof.stem; base=target.rsplit('.',1)[0]; root=(src/'reductions'/(base+'.lean')).read_bytes()
assert blob(root)=='e54a83220f9c5802e87c2fc0f06f801618cce7df'
assert (digest(proof.read_bytes()),blob(proof.read_bytes()),len(proof.read_bytes())) == ('1b73f2f396569430c5f41a375b9e251b7af035531b1819d0c35b0a99d3131165','072a5e224e287f1ea98228514f01f7dcd2b6a887',501522)
assert (folder/'rebuild'/proof.name).read_bytes() == proof.read_bytes()
assert text.count((src/'certificate.lean').read_text().strip())==1
assert re.findall(r"^import (.*)$",text,re.M)==["OMAReductions.R_"+base.replace(".","_"),"Mathlib"]
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|run_tac)\b",text)
assert not re.search(r"^namespace OMA\.R_",text,re.M)
assert set(re.findall(r"^set_option (.*)$",text,re.M))=={'maxHeartbeats 0 in','maxRecDepth 30000 in'}
old={}; names={}; edges=[]; endpoints=[]; partitions=[]
for r in rows:
    data=(src/'inputs'/(str(r['seq'])+'.lean')).read_bytes()
    assert blob(data)==r['git_blob'] and digest(data)==r['sha256']
    raw=archive[str(r['seq'])]; assert digest(raw.encode())==r['receipt_sha256']
    v=json.loads(raw); assert v['ok'] and v['verdict']=='accepted' and v['file']==r['path']
    newline=v['log'].split('OMA_AUDIT_')[-1].splitlines()[-1]
    expected=['propext'] if v['type']=='reduction' else ['propext','Classical.choice','Quot.sound']
    assert newline=="'"+v['theorem']+"' depends on axioms: ["+', '.join(expected)+']'
    old[Path(r['path']).stem]=data.decode()
def props(s):
    return {n:norm(v) for n,v in re.findall(r'^def (H\d+) : Prop :=\n(.*?)\n\n',s,re.S|re.M)}
reds={k:s for k,s in old.items() if re.search(r'\.R\d+$',k)}
scopes=dict(re.findall(r'^namespace (OMA\.W315Gap112Cases\w+)\n(.*?)^end \1$',text,re.S|re.M))
for k,s in reds.items():
    matches=[scope for scope,t in scopes.items() if props(s)==props(t)]
    assert len(matches)==1
    names[k]=matches[0]
registered=props(root.decode())['H4']
def colors(statement):
    pat=r'r \(Fin.ofNat 217 (\d+)\) = (true|false) →'
    return re.sub(pat,'',statement).split(),dict(re.findall(pat,statement))
for k,s in reds.items():
    renamed=s.split('import Mathlib\n',1)[1].strip()
    for key in sorted(names,key=len,reverse=True):
        renamed=renamed.replace(ns(key),names[key])
    assert renamed in text
    goal=k.rsplit('.',1)[0]
    higher = registered if goal==target else props(reds[goal.rsplit('.',1)[0]])[goal.rsplit('.',1)[1]]
    oldcore,oldcolors=colors(higher)
    arms=[colors(arm) for arm in props(s).values()]
    assert all(core==oldcore and oldcolors.items()<=a.items() for core,a in arms)
    additions=sorted(set.union(*(set(a) for _,a in arms))-set(oldcolors),key=int)
    for vals in product(['true','false'],repeat=len(additions)):
        given=dict(oldcolors,**dict(zip(additions,vals)))
        assert sum(a.items()<=given.items() for _,a in arms)==1
    partitions.append({'target':goal,'arity':len(arms),'assignments':2**len(additions),'positions':list(map(int,additions))})
applications={name:(t,fn,parts.split()) for name,t,fn,parts in re.findall(
     r'^theorem ([\w.]+) : ([\w.]+) :=\n  ([\w.]+)\n((?:    [\w.]+(?:\n|$)){3,4})',text,re.M)}
assert len(applications)==13
transfer=text.split('private theorem endpointTransfer :',1)[1].split('\nnamespace Heap',1)[0].strip()
transfer_head,transfer_main=transfer.split(' := by\n',1)
callback='(∀ c : Nat → Bool, (∀ i, i < 217 → r (Fin.ofNat 217 i) = c i) → NoRedTriples c → NoBlueRuns c → Compatible initial c → False) →'
assert norm(transfer_head).startswith('∀ r : Fin 217 → Bool, '+callback+' r 108 = true →')
assert not re.search(r'\b(?:p|e)(?:74|77|80|83)\b',transfer)
node_totals=Counter();visited_keys=set()
def visit(k,term):
    assert k not in visited_keys;visited_keys.add(k)
    original=old[k]
    if k in reds:
        t,fn,args=applications[term]
        higher,hn=k.rsplit('.',1)[0].rsplit('.',1)
        assert t==(ns(higher) if higher==base else names[higher])+'.'+hn and fn==names[k]+'.main'
        assert len(args)==len(props(original))
        for h,argument in enumerate(args,1):
            child=k+'.H'+str(h)
            visit(child if child in old else child+'.R1',argument)
        return
    h=re.search(r'^namespace OMA\.W315Gap112Heap(\d+)$',original,re.M)[1]
    assert term=='OMA.W315Gap112Case4Certificate.Heap'+h+'.endpointCase'
    scope=text.split('\nnamespace Heap'+h+'\n')[1].split('\nend Heap'+h+'\n')[0]
    owner,hn=k.rsplit('.',1)
    assert owner in names
    orig_type,orig_body=original.split('def endpointCase :',1)[1].split(' := by\n',1)
    assert norm(orig_type)==props(reds[owner])[hn]
    new_type,new_body=scope.split('def endpointCase :',1)[1].split(' := by\n',1)
    assert new_type.strip()==names[owner]+'.'+hn
    # Verify the branch-local obstruction, prefix and checker code exactly,
    # including the full Boolean hint table and the c0 closure.
    for start,end in [('private def board','private def splitHint'),('private def splitClosed','private def prefix0'),('private def Forces','def endpointCase :')]:
        assert (start+original.split(start,1)[1].split(end,1)[0].rstrip()) in text
    for start,end,end2 in [('private def splitHint','private def splitClosed','private def prefix0'),('private def prefix0','private def s0','private def s0'),('private def obstructionFor','private def Forces','def endpointCase :')]:
        assert original.split(start,1)[1].split(end,1)[0].strip()==scope.split(start,1)[1].split(end2,1)[0].strip()
    # Specialize the shared transfer to each actual endpoint and reverse the
    # abstraction. Recover the original proof up to whitespace, including every
    # converted color (both polarities), extension bound, and obstruction call.
    intro=orig_body.splitlines()[0].strip(); pnames=intro.split()[2:-5]
    assert all(re.fullmatch(r'p\d+',p) for p in pnames)
    assert norm(new_body)==' '.join([intro,'refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue','intro ext hc','exact obstructionFor ext']+
                                   [f'((hc {p[1:]} (by decide)).symm.trans {p})' for p in pnames])
    assert norm(orig_type).split('r 108 = true →',1)[1]==norm(transfer_head).split('r 108 = true →',1)[1]
    facts=re.findall(r'r \(Fin.ofNat 217 (\d+)\) = (true|false) →',orig_type.split('r 108 = true →',1)[0])
    assert ['p'+str(n) for n,_ in facts]==pnames
    generic=transfer_main.replace('intro r closed h108 h112 hgap noRed noBlue',intro)
    generic=generic.replace('  have forces :',''.join(f'  have e{n} : ext {n} = {c} := (hc {n} (by decide)).symm.trans p{n}\n' for n,c in facts)+'  have forces :',1)
    generic=generic.replace('(closed ext hc)','(obstructionFor ext '+' '.join('e'+n for n,c in facts)+')')
    old_body=orig_body.split('end OMA.W315Gap112Heap'+h)[0].strip()
    assert norm(generic)==norm(old_body)
    source_nodes,state_defs=parse_original(original)
    anchors={int(i):expr for i,expr in re.findall(r'^private theorem c(\d+) : Closed s\1 :=\n  ([^\n]+)$',scope,re.M)}
    kept={int(i):expr for i,expr in re.findall(r'^private def s(\d+) : State := ([^\n]+)$',scope,re.M)}
    assert kept.keys()==anchors.keys() and all(state_defs[i]==v for i,v in kept.items())
    packets={int(i):int(hexadecimal,16) for i,hexadecimal in re.findall(r'^private def packet(\d+) : Nat := (0x[0-9a-f]+)$',scope,re.M)}
    fuel={}
    for i,expr in anchors.items():
        if i in packets:
            mt=re.fullmatch(r'validatesPacked_sound \(check 218\) \(check_sound 218\) (\d+) packet'+str(i)+r' s'+str(i)+r' \(by decide \+kernel\)',expr)
            assert mt; fuel[i]=int(mt[1])
        else:
            assert 'private def c%d : Closed s%d :=\n  %s'%(i,i,expr) in original
    seen=set();stats=Counter()
    def check_edges(i):
        assert i not in seen;seen.add(i)
        tag,args,children=source_nodes[i]
        if tag=='branch':
            assert state_defs[children[0]]==f'choose s{i} {args[0]}' and state_defs[children[1]]==f'erase s{i} {args[0]}'
        elif tag=='forced':
            assert state_defs[children[0]]==f'choose s{i} {args[2]}'
        stats[tag]+=1
        return tag,args,children
    def packet(root_id,value,f):
        # Read low-order bits by offset rather than by the builder's encoder
        # or its paired decoder. Compare each parsed node to its archived edge.
        cursor=0
        start_count=len(seen)
        def take(w):
            nonlocal cursor
            field=(value//(2**cursor))%(2**w);cursor+=w;return field
        def node(i,remaining):
            assert remaining>0
            tag,args,children=check_edges(i)
            t=take(2); decoded=['terminal','branch','forced','conflict'][t]
            field_widths=[(32,), (8,), (8,4,8), (8,4)][t]
            assert decoded==tag and tuple(take(w) for w in field_widths)==args
            assert len(children)==[0,2,1,0][t]
            return max([0]+[node(j,remaining-1) for j in children])+1
        height=node(root_id,f)
        assert value//(2**cursor)==0 and height==f
        return cursor, len(seen)-start_count
    widths=[]
    def check_anchor(i):
        assert i in anchors
        if i in packets: widths.append(packet(i,packets[i],fuel[i]));return
        _,_,children=check_edges(i)
        for j in children:check_anchor(j)
    check_anchor(0);assert seen==source_nodes.keys()
    stats['packets']=len(packets);stats['original_states']=len(seen)
    node_totals.update(stats)
    endpoints.append({'target':k,'heap':int(h),'color_transfers':len(facts),'max_packet_fuel':max(fuel.values()),
                      'max_encoded_bits':max(n for n,_ in widths),'max_packet_nodes':max(n for _,n in widths),**stats})
visit(target+'.R1','OMA.solution');assert visited_keys==old.keys()
assert len(endpoints)==38 and [e['arity'] for e in partitions].count(3)==2
print('types',sum(x['arity'] for x in partitions),'truth table',sum(x['assignments'] for x in partitions),'totals',node_totals)
data={'status':'pass for independent mathematical and structural review','target':target,'target_type':ns(base)+'.H4',
      'candidate_sha256':digest(proof.read_bytes()),'candidate_git_blob':blob(proof.read_bytes()),'candidate_bytes':proof.stat().st_size,
      'registered_statement':registered,'parent_blob':blob(root),'deterministic_rebuild':True,
      'certificate_sha256':digest((src/'certificate.lean').read_bytes()),'review_script_sha256':digest(Path(__file__).read_bytes()),
      'scope':'Standalone proof of canonical H4. Earlier raw receipts establish the archived per-leaf and per-reduction checks.',
      'archive_commit':'35b54fea7f75b00d7e1eb7e8c2e27620883af0ab','raw_accepted_verdict_sequences':sorted(r['seq'] for r in rows),
      'sha256_of_all_51_archived_verdicts_checked':True,'kernel_run_of_combined_candidate_in_this_review':False,
      'logic':[
      'The two low-order bits dispatch to the terminal, binary, forced and conflict forms. Payloads carry an unsigned 32-bit terminal index, 8-bit points and row starts, and 4-bit steps. The left subtree returns the suffix given to the right. Fuel decreases down every branch. All concrete packets consumed their complete encoding with the exact declared height, and the decoded tag, operands, child order and state transitions match the accepted state trees.',
      'A natural-number encoding can omit leading zero bits. Soundness does not depend on a unique or faithful encoder: partial decoding must yield some tree and residual zero before the already sound validates function checks that tree. A malformed encoding that decodes to a different valid proof still needs that proof of closure. Empty rows and singleton forces require their independently justified exact row predicates; unrestricted branch points are sound because both choices close. Fuel exhaustion rejects.',
      'For each of the 38 endpoints, specializing the new generic endpointTransfer callback recovers the complete original endpoint proof up to whitespace. Each local type equals the correct archived registered branch proposition. Each fixed color is transported in the correct direction using r(i)=c(i) below 217, with the original Boolean polarity. The obstruction remains universal over compatible counterexample colorings. The explicit extension sets position 217 red and all finite-index bounds, red/blue run alternatives and the endpoint d in Fin 109 are preserved.',
      'All 13 archived reductions occur modulo local namespace renaming. Every case partition is exhaustive and disjoint when enumerating the Boolean assignments to its new split positions. All child theorem slots are covered exactly once, including the two three-premise reductions; the final OMA.solution has exactly the canonical H4 type, without unlanded imports or temporary external assumptions.'],
      'partition_truth_assignments':sum(x['assignments'] for x in partitions),'matched_application_arguments':sum(x['arity'] for x in partitions),
      'proof_graph_totals':node_totals,'endpoints':endpoints,'partitions':partitions,
      'assurance_limit':'Verified the packed source against the archived search trees and their original raw Lean verdicts. A new official Lean verdict for the assembled H4 is a separate observation.'}
out=folder/'green14-h4-independent-review.json';out.write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n');print(out,digest(out.read_bytes()))
