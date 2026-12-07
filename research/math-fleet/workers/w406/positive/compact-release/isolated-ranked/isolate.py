"""Isolate every actual-cut acceptance equality without changing a single state, cursor, or edge."""
from pathlib import Path
import re,json,hashlib
from collections import Counter

def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
here=Path(__file__).resolve().parent
source=(here/'CurrentRanked.lean').read_text()
assert blob(source.encode())=='cff60c00c3e4c6f94f6e4c1741d335b64cdfb88a'

outer = """private abbrev AcceptedAt (s : State) (cursor : ℕ) (cuts : List Accepted) : Prop :=
  (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true

private structure Checked (s : State) where
  cursor : ℕ
  cuts : List Accepted
  passed : PLift (AcceptedAt s cursor cuts)

private def packetCut (s : State) (cursor : ℕ) (cuts : List Accepted)
    (ok : PLift (AcceptedAt s cursor cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Checked s :=
  ⟨cursor,cuts,ok⟩

private abbrev cut (code : ℕ) := @packetCut (unpackState code)

private def A {s : State} (q : Checked s) : Accepted :=
  ⟨s,verifyPolicyChunk s q.cuts rowPolicy 0 q.cursor q.passed.down⟩

namespace Checks
noncomputable section
"""
inner="""private abbrev ZeroPassed (s : ℕ) (cuts : List ZeroCut) : Prop :=
  (runZero (state (decode s)) cuts packet (decode s).prior (decode s).before).1 = true

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private structure CheckedZero (s : ℕ) where
  cuts : List ZeroCut
  passed : PLift (ZeroPassed s cuts)

private structure CheckedMixed (s : ℕ) where
  zs : List ZeroCut
  ps : List PositiveCut
  passed : PLift ((runM (decode s) zs ps).1 = true)

private def C (s : ℕ) (cuts : List ZeroCut)
    (ok : PLift (ZeroPassed s cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedZero s :=
  ⟨cuts,ok⟩

private def M (s : ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : PLift ((runM (decode s) zs ps).1 = true) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedMixed s :=
  ⟨zs,ps,ok⟩

private def Z {s : ℕ} (h : CheckedZero s) : ZeroCut :=
  ⟨⟨state (decode s),verifyZeroChunk _ h.cuts packet (decode s).prior (decode s).before h.passed.down⟩,(decode s).after⟩

private def P {s : ℕ} (h : CheckedMixed s) : PositiveCut :=
  ⟨(decode s).root,verifyMixedChunk _ h.zs h.ps packet (decode s).prior (decode s).before h.passed.down,(decode s).after⟩

namespace Checks
noncomputable section
"""
o0=source.index('private def packetCut (s : State)')
o1=source.index('private def p0 :=',o0)
o2=source.index('theorem closed_44_71_0_',o1)
i0=source.index('private def C (code : ℕ)',o2)
i1=source.index('private def a0 :=',i0)
i2=source.index('theorem closed_45_47_1_',i1)

def upgrade(section,which):
    seen={};edges=[]
    out=[]
    for line in section.strip().splitlines():
        if not line.strip():continue
        m=re.fullmatch(r'private def (\w+) := (\w+) (.+)',line)
        if not m:raise ValueError(line[:150])
        name,ctor,args=m.groups();assert name not in seen
        if which=='outer':
            assert ctor in ('cut','packetCut')
            m2=re.fullmatch(r'(.+? (?:0x[0-9a-f]+|0)) (\[[\w,]*\])',args)
            assert m2,(name,args)
            prefix,children=m2.groups();groups=[(children,'A')]
        else:
            m2=re.fullmatch(r'(0x[0-9a-f]+) (\[[\w,]*\])(?: (\[[\w,]*\]))?',args)
            assert m2 and ctor in ('C','M'),(name,args)
            prefix,z,p=m2.groups();groups=[(z,'Z')]
            if ctor=='M':assert p is not None;groups.append((p,'P'))
            else:assert p is None
        new=[prefix]
        for part,projection in groups:
            children=part.strip('[]').split(',') if part!='[]' else []
            for child in children:
                assert seen.get(child)==projection,(name,child,seen.get(child),projection)
                edges.append((name,child,projection))
            new.append('['+','.join(projection+' '+child for child in children)+']')
        seen[name]=('A' if which=='outer' else ('Z' if ctor=='C' else 'P'))
        out.append(f'def {name} := {ctor} '+' '.join(new))
    return '\n'.join(out)+'\nend\nend Checks\n\n',seen,edges

o,os,oe=upgrade(source[o1:o2],'outer')
i,ins,ie=upgrade(source[i1:i2],'inner')
assert len(os)==171 and len(oe)==167
assert Counter(ins.values())=={'Z':1872,'P':188} and len(ie)==2059
middle=source[o2:i0]
for k in range(167,171):
    a=f'cut{k}.proof';assert middle.count(a)==1
    middle=middle.replace(a,f'(A Checks.cut{k}).proof')
tail=source[i2:];assert tail.count('a2059.proof')==1
out=source[:o0]+outer+o+middle+inner+i+tail.replace('a2059.proof','(P Checks.a2059).proof')
assert '<m ∧' not in out and '0<m' not in out and len(out.encode())<=524288
assert out.count('theorem OMA.solution')==1
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',out)
b=out.encode();(here/'Isolated.lean').write_bytes(b)
receipt={'ranked_source_blob':blob(source.encode()),'source_bytes':len(b),'source_blob':blob(b),
 'sha256':hashlib.sha256(b).hexdigest(),'outer':len(os),'outer_internal_edges':len(oe),
 'zero':1872,'positive':188,'inner_internal_edges':len(ie),'numeric_terms_unchanged':True,
 'outer_distinct_terminal_projections':4,'inner_final_projection':'P Checks.a2059',
 'checker_fault_replaced':{'original_run':47705939754,'original_job':146260379763,
 'original_receipt_blob':'2472ebdeafaf4910582d0f5930ea1733af8d41a1','reason':'6 GiB cgroup OOM after 895.91s in Lean'},
 'isolation':'Each literal constructs a Type-valued record containing its closed Boolean proof as PLift. The original soundness theorem consumes its .down only when a checked cut is used.',
 'sources':['TheBarLab registered recurrence','W43/W36 search','W114 exact price certificates','W406 ranked state serialization','W844 stock-accepted isolated PLift checkpoint pattern']}
(here/'isolated.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))

