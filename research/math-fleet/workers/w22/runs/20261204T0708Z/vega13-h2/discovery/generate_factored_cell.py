"""Cache both graph-matrix products per policy, with exact kernel table checks."""
from pathlib import Path
import argparse, hashlib, json
import generate_affine_cell as G

def generate(src,out):
    G.main(src,out);s=out.read_text().replace('import AffineEnergy','import FactorPullback');data=json.loads(src.read_bytes());ps=data['nodes'][0]['certificate']['policies'];m=len(ps)
    tables=[];names=[];checks=[];hs=[]
    for k,p in enumerate(ps):
        A=p['coefficients'];B=[[sum(A[j][q]for j in range(13)if(min(i,j),max(i,j))in G.EDGES) for q in range(13)] for i in range(13)]
        Q=[[sum(A[i][p]*B[i][q]for i in range(13))for q in range(13)]for p in range(13)]
        decl=lambda tag,mat:f'def {tag}{k} : Quadratic 13 := '+G.vec([G.vec(row)for row in mat])+'\n'
        tables.append(decl('n',B)+decl('q',Q))
        annot='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1600000 in\n'
        checks.append(annot+f'private theorem nb{k} : ∀ i j, n{k} i j = FactorPullback.neighborTable graph p{k} i j := by decide +kernel\n')
        checks.append(annot+f'private theorem cq{k} : ∀ i j, q{k} i j = FactorPullback.contract p{k} n{k} i j := by decide +kernel\n')
        checks.append(f'private theorem valid{k} : margin graph {p["denominator"]} p{k} = FactorPullback.fastMargin {p["denominator"]} q{k} :=\n  FactorPullback.valid graph {p["denominator"]} p{k} n{k} q{k} nb{k} cq{k}\n')
    decl='\n'.join(tables+checks)+f'\ndef Q : Fin {m} → Quadratic 13 := '+G.vec(['q'+str(k) for k in range(m)])+'\n'
    decl+=f'theorem checked_factor (k : Fin {m}) : margin graph (D k) (A k) = FactorPullback.fastMargin (D k) (Q k) := by\n  fin_cases k\n'+''.join(f'  · exact valid{k}\n'for k in range(m))
    s=s.replace('import Mathlib.Data.Fin.VecNotation','import Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.FinCases')
    s=s.replace('def lhs : Quadratic 13 := sumMatrices Finset.univ fun k => scale (b k) (margin graph (D k) (A k))',decl+'\ndef lhs : Quadratic 13 := sumMatrices Finset.univ fun k => scale (b k) (FactorPullback.fastMargin (D k) (Q k))')
    s=s.replace('  simpa only [lhs, eval_sumMatrices, eval_scale] using h','  simpa only [lhs, eval_sumMatrices, eval_scale, checked_factor] using h')
    out.write_text(s); print('Factored source:',len(s.encode()),'bytes,',2*m,'individually checked matrix tables.',hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('packet',type=Path);parser.add_argument('output',type=Path);a=parser.parse_args();generate(a.packet,a.output)
