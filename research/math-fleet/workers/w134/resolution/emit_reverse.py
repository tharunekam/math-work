"""Assemble a standalone H1/H2/H3/H4 proof from independently replayed resolution chains."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,sys,hashlib,importlib.util


def load_as(file, name):
    s=importlib.util.spec_from_file_location(name,file);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m


def main(a):
    em=load_as(a.numeric,"numerics")
    sys.path.insert(0,str(a.geometric.resolve().parent))
    gm=load_as(a.geometric,"geocodec")
    asm=load_as(a.assemble,"semantics")
    with TemporaryDirectory(dir=a.output.parent) as tmp:
        raw=Path(tmp)/'proof.lrat'
        if a.lrat.suffix=='.gz':
            raw.write_bytes(gzip.decompress(a.lrat.read_bytes()))
        else: raw=a.lrat
        variables,lits,hs,initial=em.read_proof(a.cnf,raw)
    n=len(hs)
    # read_proof returns original forward RUP chains. Our rule resolves in reverse.
    parents=[list(reversed(r)) for r in hs]
    template=a.template.read_text()
    pre,post=asm.assemble(template,a.case,asm.physical_codes(a.cnf_module,variables),initial)
    pre=pre[:pre.index("namespace W93Rup\n")]
    pre+='''namespace W93Rup
abbrev Clause := List Nat
def Satisfied (p : Nat → Prop) (clause : Clause) : Prop := ∃ l ∈ clause, p l
end W93Rup
'''
    core=a.calc.read_text().replace('import Mathlib\n','',1)
    core=core[:core.index('\nexample :')]+'\nend W134Resolution\n'
    source=gm.geometric_data(variables,lits[:initial],em.array)
    reason=min((em.table('reason',parents,c,d) for c,d in [(5,6),(6,6),(6,7),(7,7),(7,8),(8,7)]),key=len)
    proof=f'''
def db (i : Nat) := geoInput i
def opp (l : Nat) : Nat := if l % 2 = 0 then l+1 else l-1
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem end_empty : W134Resolution.lookup {initial} (fun j => W134Resolution.encode (db j))
    (W134Resolution.build {initial} (fun j => W134Resolution.encode (db j)) reasonList {n}) {initial+n-1} = (0,0) := by
  decide +kernel
theorem unsat (v : Nat → Bool) (hi : ∀ j, j < {initial} →
    ∃ l ∈ db j, v (l / 2) = decide (l % 2 = 1)) : False := by
  apply W134Resolution.contradiction (v := v) (parents := reasonList) (k := {n}) (j := {initial+n-1}) _ end_empty
  intro j hj
  obtain ⟨l, hm, hv⟩ := hi j hj
  exact W134Resolution.encode_sat v hm hv
end W93Proof
'''
    old='apply W93Proof.unsat (model h) (opposite h)'
    assert post.count(old)==1
    post=post.replace(old,'apply W93Proof.unsat (fun i => W40Rules.atomValue h (atom i))')
    final=pre+core+'\nnamespace W93Proof\n'+source+reason+proof+post
    a.output.write_text(final)
    print(len(variables),initial,n,sum(map(len,parents)),len(source.encode()),len(reason.encode()),len(final.encode()),hashlib.sha256(final.encode()).hexdigest())


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for a in ('cnf','lrat','output','template','cnf_module','numeric','geometric','assemble','calc'):p.add_argument(a,type=Path)
    p.add_argument('--case',type=int,required=True,choices=(1,2,3,4));main(p.parse_args())
