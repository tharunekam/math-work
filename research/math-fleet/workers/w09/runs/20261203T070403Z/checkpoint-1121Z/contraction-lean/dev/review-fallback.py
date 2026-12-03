"""Build and statically lint an illustrative compliant four-branch root reduction, without compiling or publishing."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parents[2]
ws = base.parent
checker = ws / 'lean-runtime/checker'
dest = base/'contraction-lean'/'review'
dest.mkdir(exist_ok=True)
old = (ws/'intake/mo-121687.R1.lean').read_text()
source = old.replace('OMA.R_mo_121687_R1','OMA.R_mo_121687_R2')
a = source.index('def H2 : Prop :=')
b = source.index('\nsection CoefficientCalculations',a)
h2 = source[a:b].strip()
needle = '4 ≤ n → ∀ A'
assert h2.count(needle)==1
source = source[:a]+'\n\n'.join(h2.replace('def H2',f'def H{i}').replace(needle,cut+' → ∀ A') for i,cut in
    [(2,'4 ≤ n → n < 40'),(3,'40 ≤ n → n ≤ 228'),(4,'229 ≤ n')])+source[b:]
source = source.replace('H1 → H2 → type_of%', 'H1 → H2 → H3 → H4 → type_of%')
source = source.replace('intro hround hmean n hn','intro hround hsmall hfinite hinfinite n hn')
i = source.index('  have havg := hmean')
j = source.index('  dsimp only\n  intro m',i)
source = source[:i]+'''  have hposA : ∀ i m, 0 ≤ (A i).coeff m :=
    fun i m => by simpa only [coeff_zero] using (cmp _ _).1 (ha i) m
  have hchainA : ∀ i j, i ≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m :=
    fun i j hij => (cmp _ _).1 (haord hij)
  have havg : ∀ m, (C ((1/2 : ℚ)^n) * ∑ S, rounded S).coeff m ≤
      ((C (1/(n : ℚ)) * ∑ i, A i)^(2*n-2)).coeff m := by
    by_cases h : n<40
    · exact hsmall n hn4 h A hposA hchainA
    by_cases k : n≤228
    · exact hfinite n (by omega) k A hposA hchainA
    exact hinfinite n (by omega) A hposA hchainA
'''+source[j:]
p=dest/'R2RangeReview.lean'
p.write_text(source)
with TemporaryDirectory() as td:
    tmp=Path(td)
    (tmp/'statements').mkdir()
    (tmp/'reductions').mkdir()
    st = subprocess.check_output(['git','-C',str(checker),'show','HEAD:statements/mo-121687.lean'])
    (tmp/'statements/mo-121687.lean').write_bytes(st)
    (tmp/'reductions/mo-121687.R2.lean').write_text(source)
    run = subprocess.run([sys.executable,'-I',str(checker/'tools/lint.py'),'reductions/mo-121687.R2.lean',
                          str(checker/'data/catalog.json')],cwd=tmp,capture_output=True,text=True,check=True)
    result=json.loads(run.stdout)
    assert result['ok']
    result['source_sha256']=sha256(source.encode()).hexdigest()
    result['pinned_statement_sha256']=sha256(st).hexdigest()
    result['checker_git_head']=subprocess.check_output(['git','-C',str(checker),'rev-parse','HEAD'],text=True).strip()
    result['linter_sha256']=sha256((checker/'tools/lint.py').read_bytes()).hexdigest()
    result['compile_status']='lint only; no Lean compilation was run for this illustrative layout'
    (dest/'R2RangeReview.lint.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(result['ok'],len(source.encode()),result['source_sha256'],result['pinned_statement_sha256'])
