from pathlib import Path
import graphlib, subprocess, os, json, re, sys, hashlib, time
work=Path(__file__).resolve()
repo=Path('../candidate').resolve()
mathlib=Path.cwd()
evidence=Path('../evidence').resolve()
entries={
 "research/sierpinski-egyptian-fractions/offset-divisors/AdaptiveDivisors.lean": "c46c0ac8d95a16f26630d0561ce2cdc83213430b",
 "research/sierpinski-egyptian-fractions/offset-divisors/ElementaryNonresidues.lean": "90a57aacfac71b76347cd70b83fbd9e6f4710840",
 "research/sierpinski-egyptian-fractions/offset-divisors/AdaptiveNormFactors.lean": "154bf6bbbbcab3e918b3d8721d81683173390c7d",
 "research/sierpinski-egyptian-fractions/offset-divisors/ExactOffsetCriterion.lean": "de6abb6485b16e8fc8fac464fc057f69d2219c20",
 "research/sierpinski-egyptian-fractions/divisor-sieve/pure-nested-through-1e19/NestedCoreInit.lean": "d586bb025478f7db33026173130bf807c9ad7f15",
 "research/sierpinski-egyptian-fractions/offset-divisors/FixedOffsetDensity.lean": "dbc6b27b7c77858b3f2c5860e6beac2da5ccdbbf",
 "research/sierpinski-egyptian-fractions/offset-divisors/ExactRowCore.lean": "be41df71686f76233cb6cbaec2b8a41c19e26f11",
 "research/sierpinski-egyptian-fractions/offset-divisors/MaskedMoving.lean": "719542ac965b5e60ef6eeb68756b8d40c5b7b44b",
 "research/sierpinski-egyptian-fractions/offset-divisors/FixedCubicStructure.lean": "d2838d565312c0d0d69938b383d173a454e76d6b",
 "research/sierpinski-egyptian-fractions/offset-divisors/ExactRowProfiles.lean": "a78509eed58c9ce6d4b0766ef3d483aa01bbc1af",
 "research/sierpinski-egyptian-fractions/offset-divisors/Offset29Core.lean": "f9c075214fe394b47f06feee8ecd7693fdfe2910",
 "research/sierpinski-egyptian-fractions/offset-divisors/MovingOffsets.lean": "6a49846b0b10fdff34a65d5637f9af7c574ed502",
 "research/sierpinski-egyptian-fractions/offset-divisors/MixedCubicDivisor.lean": "61f4e3242769ba4170da152a0351a6144bfd9e0f",
 "research/sierpinski-egyptian-fractions/offset-divisors/MaskedRelativeDensity.lean": "c14e5ec11dcaa7b02e618f4fa1712817feda8410",
 "research/sierpinski-egyptian-fractions/offset-divisors/Offset29Witness.lean": "d9f142c79d7a6d7899cdf4b1e2d3777d84286feb",
 "research/sierpinski-egyptian-fractions/offset-divisors/OffsetSieve.lean": "a1122927141c17e9ac43d74cb264764f410b2886",
 "research/sierpinski-egyptian-fractions/offset-divisors/QuadraticNorm.lean": "031e617c10026a2cdf54d6a31f73e7b060f0f624",
 "research/sierpinski-egyptian-fractions/offset-divisors/OffsetNineteen.lean": "08657f09c24ba2280627d4f70697982e81dac4ac",
 "research/sierpinski-egyptian-fractions/offset-divisors/OffsetDivisors.lean": "b267b128f586cba2a83d7b967a482a0edcad0173",
 "research/sierpinski-egyptian-fractions/offset-divisors/PrimeOrderOffsets.lean": "6b020061cc990d925306c0f026b7d8dea6f8093b",
 "research/sierpinski-egyptian-fractions/offset-divisors/SquareShift.lean": "c1fd20c0d358f11292d6c655958a6020165fd4ee",
 "research/sierpinski-egyptian-fractions/offset-divisors/SharpRowCore.lean": "0d37f46e5adcb81489da63d023c45143ef564892",
 "research/sierpinski-egyptian-fractions/offset-divisors/SharpRows.lean": "2a6c5835394038def1469e31aa1e35f8578a75aa",
 "research/sierpinski-egyptian-fractions/offset-divisors/RegisteredShiftFamily.lean": "3b40a8353e2c8f6bb350be697adf6a21a46ab897",
 "research/sierpinski-egyptian-fractions/offset-divisors/ScaledResidueGrowth.lean": "0d4cca3ba675a96706cd1048da6cc46343529662",
 "research/sierpinski-egyptian-fractions/offset-divisors/nested/NestedPrimeObstruction.lean": "2eb42a593e423628652eee156fa271e5ba1aa652",
 "research/sierpinski-egyptian-fractions/offset-divisors/nested/NestedArithmetic.lean": "629df79f22c9365423ccbd28ed926490591b8209",
 "research/sierpinski-egyptian-fractions/offset-divisors/nested-finite-exclusion/NestedFactorWindow.lean": "2514bd577df64593a2286176bd874598f8fdea25",
 "research/sierpinski-egyptian-fractions/offset-divisors/nested/NestedWitnessAudit.lean": "ad6433e0b26431e8da3d8f48935f282dd373162c"
}
files={}
for p,sha in entries.items():
 f=repo/p
 assert subprocess.check_output(['git','-C',str(repo),'hash-object',str(f)],text=True).strip()==sha
 assert f.stem not in files
 files[f.stem]=f.read_bytes()
f=Path('../historic/research/sierpinski-egyptian-fractions/finite-1e16/RangeSixteen.lean')
assert subprocess.check_output(['git','hash-object',str(f)],text=True).strip()=='c408299b8fd14f9deb5b135e191a7577938f476d'
files['RangeSixteen']=f.read_bytes()
for k,b in files.items():(mathlib/(k+'.lean')).write_bytes(b)
deps={k:list(sorted(set(re.findall(r'^import\s+([A-Za-z0-9_.]+)',b.decode(),re.M)) & set(files))) for k,b in files.items()}
order=list(graphlib.TopologicalSorter(deps).static_order())
assert len(order)==30
out={}
for m in order:
 blocked=[p for p in deps[m] if out[p].get('exit')!=0]
 if blocked:out[m]={'blocked':blocked};continue
 obs=evidence/m;obs.mkdir(exist_ok=True)
 cmd=['lean','-j2','-DElab.async=false']
 if m!='RangeSixteen':cmd+=['-DwarningAsError=true']
 cmd+=['-o',m+'.olean',m+'.lean']
 start=time.monotonic()
 with (obs/'stdout').open('wb') as so,(obs/'stderr').open('wb') as se:
  try: rc=subprocess.run(cmd,stdout=so,stderr=se,timeout=2700).returncode
  except subprocess.TimeoutExpired:rc=124
 out[m]={'command':cmd,'exit':rc,'source_sha256':hashlib.sha256(files[m]).hexdigest(),'elapsed':round(time.monotonic()-start,3)}
 print(m,json.dumps(out[m]),flush=True)
 if rc:print((obs/'stdout').read_text(errors='replace')[-10000:],(obs/'stderr').read_text(errors='replace')[-10000:],flush=True)
 (evidence/'results.json').write_text(json.dumps(out,indent=2)+'\n')
(evidence/'results.json').write_text(json.dumps(out,indent=2)+'\n')
raise SystemExit(any(v.get('exit')!=0 for v in out.values()))
