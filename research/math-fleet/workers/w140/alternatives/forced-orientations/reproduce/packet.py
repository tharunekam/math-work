"""Generate and source-audit the W140 forced-orientation reduction and its ordinary RUP proofs."""
from argparse import ArgumentParser, Namespace
from contextlib import redirect_stdout
from hashlib import sha1,sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io
import json
import re
import sys
import os
here=Path(os.environ['W140_OUT'])
registry=Path(os.environ['W140_OMA'])
w93=Path(os.environ['W140_W93'])
sys.path.insert(0,os.environ['W140_CERT'])
import geometric_cnf
import render_w140 as render

TARGET=render.TARGET
RID=TARGET+'.R1'
NS='OMA.R_'+RID.replace('.','_')
PARENT=registry/'reductions'/(render.PARENT+'.lean')
CANONICAL=render.PARENT.replace('.','_')
OUTCOME='mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3'

def bind(t):
    return 'g '+' '.join(map(str,t))

def read_parent():
    data=PARENT.read_bytes()
    if sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!='fed3527ea7c3182327813dc1d80cbc78b6fcfbeb':
        raise ValueError('Canonical parent differs')
    statement=data.decode().split('def H1 : Prop :=\n',1)[1].split('\n\n',1)[0]
    lets,hyp=statement.split('  packet →',1)
    signs=hyp.split('\n',1)[1].rsplit('\n',1)[0]
    if len(re.findall(r'g (\d+) (\d+) (\d+) = (true|false)',signs))!=7:raise ValueError('Sign count')
    return lets+'  packet →\n'+signs+'\n',lets[lets.index('  let mono (t : Bool)'):]

def reduction(points,dest):
    base,_=read_parent()
    text=f'''import OMAReductions.R_{CANONICAL}

/-!
Under the seven signs of @paulogeyer's reduction (upstream PR 168722), a coloring
that avoids the homogeneous sets and joined chains forces two further
orientations in succession. The third lemma constructs one of the configurations
after both orientations have been fixed.
Credit: @tharunekam.
-/

namespace {NS}

'''
    A,B=map(bind,points)
    forms=[f'¬ ({OUTCOME}) → {A} = true',
           f'{A} = true → ¬ ({OUTCOME}) → {B} = true',
           f'{A} = true → {B} = true → {OUTCOME}']
    docs=[f'Avoidance forces positive orientation at {points[0]}.',f'After the first orientation, avoidance forces positive orientation at {points[1]}.','The two forced orientations produce a homogeneous set or a pair of joined chains.']
    for i,(f,d) in enumerate(zip(forms,docs),1):
        text+=f'/-- {d} -/\ndef H{i} : Prop :=\n{base}  {f}\n\n'
    text+=f'''theorem main : H1 → H2 → H3 → OMA.R_{CANONICAL}.H1 := by
  intro first second finish g
  dsimp only
  intro hp noPos _ noNeg signs tail
  by_contra noJoined
  have exclude : ¬ _ := fun config => Or.elim config noPos
    (fun rest => Or.elim rest noNeg noJoined)
  have a := first g hp signs tail exclude
  have b := second g hp signs tail a exclude
  exact exclude (finish g hp signs tail a b)

end {NS}
'''
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(text)

def checked(source,old,new):
    if source.count(old)!=1:raise ValueError('Unrecognized Lean source fragment: '+old[:70])
    return source.replace(old,new)

def prepare(original,points,child,conditions):
    # Extend only the seven archived W140 sign clauses, without touching any other definition.
    s=original
    q=re.search(r'(?m)^def units : List W40Rules.Unit := \[(.*?)\]$',s)
    if not q:raise ValueError('No geometric units')
    extra=','.join('((%d,%d,%d),%s)'%(*pt,str(bit).lower()) for pt,bit in conditions)
    s=s[:q.end()-1]+','+extra+']'+s[q.end():]
    s=checked(s,'import OMAReductions.R_'+CANONICAL+'\n','import OMAReductions.R_'+RID.replace('.','_')+'\n')
    a=s.index('/-! Credit:');z=s.index('-/',a)+2
    s=s[:a]+f'''/-! Credit: @tharunekam. W40 supplied the geometric rules and W93 supplied
the kernel-checked reverse unit propagation calculus. W140 generated an
independent refutation for orientation lemma {child} of the finite Erdős 107
step from @paulogeyer's reduction (upstream PR 168722). -/'''+s[z:]
    a=s.index('theorem semanticToStep');case=s.index('  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩',a)
    z=s.index('end W93Bridge',case);branches=s[case:z]
    branches=checked(branches,'    exact False.elim (no5 ⟨','    exact Or.inl ⟨')
    branches=checked(branches,'on5 hp ab bc cd de s1 s2 s3⟩)','on5 hp ab bc cd de s1 s2 s3⟩')
    branches=checked(branches,'    exact False.elim (no6 ⟨','    exact Or.inr (Or.inl ⟨')
    branches=checked(branches,'    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}','    apply Or.inr\n    apply Or.inr\n    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}')
    branches=checked(branches,'    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}','    apply Or.inr\n    apply Or.inr\n    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}')
    _,lets=read_parent()
    prefix=s[:a]+'def GeometricAlternative (g : Coloring) : Prop :=\n'+lets+'  '+OUTCOME+'\n\n'
    prefix+='''theorem geometricAlternative {g : Coloring} (hp : Packet g) (hx : Outcome g) : GeometricAlternative g := by
  dsimp only [GeometricAlternative]
  rcases hx with h | h | h | h
'''+branches+'end W93Bridge\n\n'
    start=f'theorem OMA.solution : {NS}.H{child} := by\n  intro g\n  dsimp only\n'
    start+='  intro hp base extra '+('a ' if child>1 else '')+'premise\n'
    start+='  obtain ⟨h0,h1,h2,h3,h4⟩ := base\n  obtain ⟨h5,h6⟩ := extra\n'
    term=bind(points[0] if child==1 else points[1])
    sign=child==3
    start+=f'  have fromSign (cut : {term} = {str(sign).lower()}) : W93Bridge.GeometricAlternative g := by\n'
    start+='''    apply W93Bridge.geometricAlternative hp
    apply W93Geom.finiteOutcome g hp
    intro u hu
    simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
'''
    deps=[f'h{j}' for j in range(7)]+(['a'] if child>1 else [])+['cut']
    start+='    rcases hu with '+' | '.join('rfl' for _ in deps)+' <;>\n      first | '+' | '.join('exact '+x for x in deps)+'\n'
    start+=(f'  cases eqn : {term} with\n  | false => exact False.elim (premise (fromSign eqn))\n  | true => rfl\n'
            if child!=3 else '  exact fromSign premise\n')
    return prefix+start

def generate(first,second,child,trace,output):
    variables,_=geometric_cnf.instance()
    points=[variables[v-1][1:] for v in (first,second)]
    conditions=([(points[0],False)] if child==1 else [(points[0],True),(points[1],child==3)])
    original_module=render.module
    def current(n,path):
        mod=original_module(n,path)
        if n=='geometric_cnf':mod.FIXED=(*mod.FIXED,*[(*pt,bit) for pt,bit in conditions])
        return mod
    try:
        render.module=current
        output.parent.mkdir(parents=True,exist_ok=True)
        buf=io.StringIO()
        # Restore the real seven-assumption module before binding the canonical input template.
        sys.modules['geometric_cnf']=geometric_cnf
        with redirect_stdout(buf):
            render.run(Namespace(w93=w93,parent=PARENT,certificate=trace,output=output))
        audit=json.loads(buf.getvalue())
    finally:
        render.module=original_module
        sys.modules['geometric_cnf']=geometric_cnf
    s=prepare(output.read_text(),points,child,conditions);output.write_text(s)
    units=re.search(r'(?m)^def units : List W40Rules.Unit := \[(.*?)\]$',s)[1]
    parsed=[(int(a),int(b),int(c),v=='true') for a,b,c,v in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',units)]
    if tuple(parsed)!=tuple(geometric_cnf.FIXED)+tuple((*p,b) for p,b in conditions):raise ValueError('Eight or nine signed assumptions differ')
    audit.update(bytes=len(s.encode()),source_sha256=sha256(s.encode()).hexdigest(),child=child,conditions=conditions)
    return audit

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('first',type=int);p.add_argument('second',type=int);p.add_argument('child',type=int);p.add_argument('trace',type=Path)
    a=p.parse_args();vars,_=geometric_cnf.instance();points=[vars[v-1][1:] for v in [a.first,a.second]]
    case=here/f'packet-{a.first}-{a.second}';reduction(points,case/'reductions'/(RID+'.lean'))
    out=case/'proofs'/(RID+f'.H{a.child}.lean')
    result=generate(a.first,a.second,a.child,a.trace,out)
    (case/f'H{a.child}-render.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
