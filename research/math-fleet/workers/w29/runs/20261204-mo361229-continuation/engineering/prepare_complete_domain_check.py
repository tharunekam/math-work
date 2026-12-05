"""Build and pin research modules for the unrestricted completion-domain theorem."""
from pathlib import Path
import re,json,hashlib,subprocess
run=Path(__file__).resolve().parents[1]
b=run.parents[1]
src=run/'lean'
v=b/'verification-zero-dimension'
prev=b/'verification-generic-line-counting'
repo=Path(subprocess.check_output(['git','-C',b,'rev-parse','--show-toplevel'],text=True).strip())
def git_source(commit,path):
 return subprocess.check_output(['git','-C',repo,'show',f'{commit}:{path.relative_to(repo)}'],text=True)
PRIME_COMMIT='2df9cf7e465cc0f7b1f8ba18f1eacceac040cbad'
ARITHMETIC_COMMIT='30081a0f4425fb8bbabeff8dfb2edac4656dcf79'
codefiles=[]
def clean(s):
 return '\n'.join(l for l in s.splitlines() if not l.startswith(('import ','public import ','#print axioms ')) and l.strip() not in ('module','@[expose] public section'))
def add(name,first,body):
 contents='import '+first+'\n\n'+body.strip()+'\n';(v/(name+'.lean')).write_text(contents);codefiles.append(name)
def raw(s):return (src/(s+'.lean')).read_text()
def crop(s,begin,end):
 t=raw(s);i=t.index(begin);return t[i:t.index(end,i)]
start=['W29MonicCount','W29Bertini','W29AffineChart','W29AffinePoints','W29PeriodicPoints','W29PrimeComponents']
for i,name in enumerate(start):
 body=git_source(PRIME_COMMIT,prev/(name+'.lean'))
 if name=='W29MonicCount':
  tag='theorem exists_away_genericLine_absolutelyIrreducible';idx=body.index(tag)
  body=body[:idx]+body[idx:].replace('{k D E : Type*} [Field k]','{k D E : Type*} [CommRing k]',1)
 (v/(name+'.lean')).write_text(body);codefiles.append(name)
# Find complete public declaration names in each self-contained namespace fragment.
rx=re.compile(r'^namespace ([.\w]+)[ \t]*\n.*?^end \1[ \t]*$',re.M|re.S)
decl=re.compile(r'^(?:(?:@\[[^\]]*\]|protected|noncomputable|public|irreducible_def)\s+)*(?:theorem|def|lemma|abbrev|structure|class|inductive)\s+([\w.\']+)',re.M)
seen=set()
def names(block):return set(decl.findall(block[0]))
for mod in codefiles:
 for m in rx.finditer((v/(mod+'.lean')).read_text()):seen.update((m[1],d) for d in names(m))
def filter_block(m):
 ns=m[1];parts=names(m);dupes={d for d in parts if (ns,d) in seen};seen.update((ns,d) for d in parts)
 if parts and dupes==parts:return ''
 t=m[0]
 for duplicate in sorted(dupes):
  if duplicate=='finite_algHom' and ns=='ProfiniteDomain.ClosedPointDegree':
   a=t.index('/-- Finite type gives a finite set of maps');z=t.index('/-- Closed points of a fixed residue degree',a);t=t[:a]+t[z:]
  else:raise RuntimeError(('unexpected overlap',ns,duplicate,sorted(parts-dupes)))
 return t
def unique(text):return rx.sub(filter_block,clean(text))
# This input is the arithmetic lane's current self-contained check, including
# the dimension-gap and two private component endpoint.
arith=git_source(ARITHMETIC_COMMIT,b/'verification-arithmetic-global-mass/probe.lean')
arth=unique(arith)
add('W29ArithmeticMass',codefiles[-1],arth)
modelnames=['UniformArithmeticIncidence','ArithmeticSpecialization','LocalizedNumberRingSpecialization','ArithmeticMonicModelEstimate','NumberFieldPolynomialModel','IntegralMonicFractionField','FractionFieldOfIntegralParameters','IntegralBertiniPointEstimate','IntegralPrimitiveBertiniModel','ArithmeticFiberPointEquiv','MonicFiberUpperBound','MonicModelAlgebra','LocalizedMonicPoints','LocalizedMonicMass','ArithmeticModelIntegerOpens','ArithmeticMassIdentification','ArithmeticBoundaryBaseChange','BirationalIntegerOpenMass','CommonArithmeticPrincipalOpen','IntegerCommonChart','ArithmeticBertiniInputs','ArithmeticMonicDimension']
extras=[unique(raw(n)) for n in modelnames]
integer_equiv=crop('NumberFieldTargetModels','noncomputable def integerOpenCongr','\n\n')
spreading='namespace ProfiniteDomain.Spreading\n\n'+integer_equiv+'\n\nend ProfiniteDomain.Spreading'
add('W29ArithmeticModels',codefiles[-1],spreading+'\n\n'+'\n\n'.join(extras).strip())
body=clean(raw('PrimeCharacteristicDomain'))+'\n\n'+clean(raw('UniformArithmeticDomainMass'))+'\n\n'+clean(raw('AllDomainTransfer'))
roots=['ProfiniteDomain.TwoComponentMass.uniform_arithmetic_domain_mass','ProfiniteDomain.profinite_completion_domain_transfer']
canonical_type_guard='''-- Lean must identify the type of the compiled proof with the pinned original proposition.
example :
    (type_of% @_root_.ProfiniteDomain.profinite_completion_domain_transfer) =
      (type_of% @_root_.OMA.S_mo_361229.main) := rfl

-- The proof itself must inhabit that proposition using its fully qualified declaration name.
example : type_of% @_root_.OMA.S_mo_361229.main :=
  @_root_.ProfiniteDomain.profinite_completion_domain_transfer'''
main='import OMAStatements.S_mo_361229\nimport '+codefiles[-1]+'\n\n'+body+'\n'+canonical_type_guard+'\n\n'+'\n'.join('#print axioms '+r for r in roots)+'\n'
(v/'probe.lean').write_text(main)
hashes={name+'.lean':hashlib.sha256((v/(name+'.lean')).read_bytes()).hexdigest() for name in codefiles}
request=json.loads((prev/'probe_request.json').read_text());request.update(research_modules=hashes,source_sha256=hashlib.sha256(main.encode()).hexdigest(),requested_helper_axiom_reports=roots,purpose='Rebuild all algebraic, arithmetic, incidence and component dependencies from Lean sources and check the whole registered mathematical implication, on the pinned upstream toolchain. Research compilation is separate from official proof intake.',timeout_seconds=1800)
(v/'probe_request.json').write_text(json.dumps(request,indent=2)+'\n')
driver=(prev/'probe_driver.py').read_text();a=driver.index('MODULES = (');z=driver.index('\n\n',a)
(v/'probe_driver.py').write_text(driver[:a]+'MODULES = '+repr(tuple(codefiles))+driver[z:])
print([(p.name,p.stat().st_size) for p in v.glob('W29*.lean')])
