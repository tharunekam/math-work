import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {writeFileSync} from 'node:fs';
import {join} from 'node:path';

function stockConventions(s){const seen=[];s=s.replace("Each numbered section retains every mathematical declaration in its source module.\nOnly module imports, module visibility and comment presentation are changed for\nthis standalone mathematical check. The manifest records original Git objects.","Each section retains the original mathematical declarations.\nThe local comparison notations are expanded, continuity is proved directly,\nand finite Big-O sums use the lambda form supplied by the pinned Mathlib.").replace("single explicit mathematical argument. Its unconditional proof is the companion\nfile BProcess.lean. This file derives both concrete exponent pairs and the\nnormalized power 27/164 with an arbitrarily small loss. The original theorem\nnames are retained. One private lemma is renamed to preserve module scope.","single explicit mathematical argument. Its unconditional proof is the companion\nstep H2. This file derives both concrete exponent pairs and the\nnormalized power 27/164 with an arbitrarily small loss. The original theorem\nnames are retained. One private lemma is renamed to preserve module scope.");s=s.replace("  exact Asymptotics.IsBigO.sum fun j hj ↦","  exact Asymptotics.IsBigO.fun_sum fun j hj ↦");s=s.replace("namespace Fleet687.Analytic\nopen Filter Topology\nopen scoped FourierTransform NNReal","namespace Fleet687.Analytic\nopen Filter Topology\nopen scoped ContDiff FourierTransform NNReal");s=s.replace(/^#print axioms [^\n]*\n/gm,'').replace(/^scoped\[Expdb\] infix:50 [^\n]+\n/gm,'').replace(/^@\[fun_prop\]\n/gm,'').replace('  unfold expSumSq\n  fun_prop','  exact (expSum_continuous a ξ).norm.pow 2').replace(/^open scoped ([^\n]+)$/gm,(line,ss)=>{const vals=ss.split(/\s+/).filter(t=>t!=='Expdb');return vals.length?'open scoped '+vals.join(' '):''});const stop=",:∧∨↔→";function transform(l){let found=0;while(true){const m=/ (≤o|=o) /.exec(l);if(!m)break;if(++found>6)throw Error(l);let at=m.index,b=at-1,k=0;for(;b>=0;b--){let c=l[b];if(')]}⟩'.includes(c))k++;else if('([{⟨'.includes(c)){if(!k)break;k--}if(!k&&stop.includes(c))break}let e=at+m[0].length,k2=0;for(;e<l.length;e++){let c=l[e];if('([{⟨'.includes(c))k2++;else if(')]}⟩'.includes(c)){if(!k2)break;k2--}if(!k2&&stop.includes(c))break}const a=l.slice(b+1,at).trim(),r=l.slice(at+m[0].length,e).trim();if(!a||!r)throw Error('bad operands '+l);seen.push([m[1],a,r]);const before=l.slice(0,b+1),padding=l.slice(b+1,at).match(/^\s*/)[0],last=l.slice(at+m[0].length,e).match(/\s*$/)[0];l=before+padding+(m[1]==='=o'?'Expdb.IsEqUpToInfinitesimal':'Expdb.IsLEUpToInfinitesimal')+' ('+a+') ('+r+')'+last+l.slice(e)}return l}return{source:s.split('\n').map(transform).join('\n'),uses:seen}}

function packetFiles(split,remainder,strip,density,zero,shape,b,critical){function once(text,a,z){let i=text.indexOf(a);if(i<0||i!==text.lastIndexOf(a))throw Error('unique '+a);return text.replace(a,z)}const parent='OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2',im='import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2\n',dH=shape.slice(shape.indexOf('  let interval'),shape.indexOf('\n\nend Fleet687.Analytic'));const hypothesis=/def H2 : Prop :=\n([\s\S]*?)\n\nlemma /.exec(split)[1];const criticalProp=`∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,\n    ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200)`;const hypothesis2=`/-- The van der Corput B-process, transferring a smooth sum to the dual scale. -/\ndef H2 : Prop :=\n${dH}\n\n/-- The B-process and Weyl differencing give the fixed critical-line exponent. -/\ndef H3 : Prop :=\n  (\n${dH.split('\n').map(l=>'  '+l).join('\n')}) →\n  ${criticalProp}\n\n/-- Ingham's density argument and the zero-free strip bound the zero variation. -/\ndef H4 : Prop :=\n  (${criticalProp}) →\n${hypothesis}\n\n`;
let reduction=split.slice(0,split.indexOf('/-- The variation of the sum over nontrivial zeros'))+hypothesis2+split.slice(split.indexOf('lemma exists_prime_of_theta_lt'));reduction=once(reduction,'open Filter Chebyshev','open Filter Chebyshev Topology\nopen scoped ContDiff FourierTransform NNReal');reduction=once(reduction,'theorem main : H1 → H2 → ','theorem main : H1 → H2 → H3 → H4 → ');reduction=once(reduction,'  intro remainder zeros','  intro remainder reflect criticalOfReflection zerosOfCritical\n  have zeros := zerosOfCritical (criticalOfReflection reflect)');reduction=once(reduction,'This reduction bounds those two errors separately.','The first bound comes from Perron truncation and the prime powers. For the second,\nvan der Corput reflection yields the complementary exponential pairs and the\ncritical-line bound. Ingham density then controls the sum over zeros.');
reduction=once(reduction,"Montgomery and Vaughan, Multiplicative Number Theory I, Corollary 17.21.","Montgomery and Vaughan, Multiplicative Number Theory II, Section 16.3\n(Corollary 16.27 in the authors' volume and 17.21 in the earlier Michigan notes).");
const proof2=im+b.replace('import Mathlib\n','import Mathlib\n\n-- Credit: @tharunekam\n')+'\ntheorem OMA.solution : '+parent+'.H2 := Fleet687.Analytic.fourier_b_process\n';const proof3=im+critical.replace('import Mathlib\n','import Mathlib\n\n-- Credit: @tharunekam\n')+'\ntheorem OMA.solution : '+parent+'.H3 := Fleet687.Analytic.criticalLineOfBProcess\n';
const namespaces={strip:'Fleet687.ZeroFreeRegion',den:'Fleet687.Ingham',sum:'Fleet687.SummedZeros'};
const stripSrc=strip.slice(strip.indexOf('open AnalyticOnNhd renaming'),strip.indexOf('theorem OMA.solution'));const d=density.slice(density.indexOf('open AnalyticOnNhd renaming')).replace(/^#print axioms [^\n]*\n/gm,'');let zz=zero.slice(zero.indexOf('open Complex Real Filter Finset'),zero.lastIndexOf('\nend OMA.'));zz=once(zz,'theorem main : H1 → H2 → '+parent+'.H2 := by','theorem variation : H1 → H2 → ShortWindow := by');let idx=zz.indexOf('/-- A Vinogradov-type zero-free strip');zz=zz.slice(0,idx)+'def ShortWindow : Prop :=\n'+hypothesis+'\n\n'+zz.slice(idx);
const proof4=im+`import Mathlib\n\n-- Credit: @tharunekam\n/-!\n# The sum over truncated zeta zeros in a five-eighths interval\n\nThe zero-free region and the contour, zero-count, and mean-square arguments\nare adapted from @carterleffen's canonical proof at blob\n1ed0f3d4a093f1457941130b286ca4496f2b0c12. The critical-line estimate\n33/200 yields density exponent 133/50. With truncation height 799/2128,\nthe horizontal strips sum to at most one quarter of the interval length.\n-/\n\nnamespace ${namespaces.strip}\n${stripSrc}\nend ${namespaces.strip}\n\nnamespace ${namespaces.den}\n${d}\nend ${namespaces.den}\n\nnamespace ${namespaces.sum}\n${zz}\nend ${namespaces.sum}\n\ntheorem OMA.solution : ${parent}.H4 := by\n  intro critical\n  obtain ⟨C, _, estimate⟩ := ${namespaces.den}.É.w843_density_exact critical\n  exact ${namespaces.sum}.variation ${namespaces.strip}.Ì.ao5 ⟨6, C, estimate⟩\n`;return{Reduction:reduction,H1:remainder,H2:proof2,H3:proof3,H4:proof4}}

const [repository,out]=process.argv.slice(2);
const hash=s=>createHash('sha256').update(s).digest('hex');
const pins={
  "reduction": {
    "commit": "5ae9eb333e873f1649c73d3d65ccaa8bb15855bf",
    "path": "research/math-fleet/workers/w843/research/explicit-formula-split/Candidate.lean",
    "sha256": "57deb673e62e5e5de6edefbd768eaf5afcba9bb109d7a7fabf195e9245cf416d"
  },
  "remainder": {
    "commit": "a90cc733e7a62ffea4b56dc7f884ac9ae8388425",
    "path": "research/math-fleet/workers/w843/research/explicit-formula-split/RemainderProof.lean",
    "sha256": "f26e81a4551b3437d0d2be0795a4102aea47351296870687779a86dfc42eee02"
  },
  "strip": {
    "commit": "343373b85f6bece225f6249f90507d313a399f2c",
    "path": "research/math-fleet/workers/w843/research/zero-distribution-split/ZeroFreeProof.lean",
    "sha256": "87017d38307faa1179679696738490db689ea2962b2d46128cc4ce313b7ed1dd"
  },
  "density": {
    "commit": "defb33bde4e005d2d50016bd0ac6c701b1b26f56",
    "path": "research/math-fleet/workers/w843/research/analytic-transfers/DensityTransfer.lean",
    "sha256": "fde2f7913e8b3d736368e5772c93c6bb46f74d954511d052be3746ee9d659d7f"
  },
  "zero": {
    "commit": "343373b85f6bece225f6249f90507d313a399f2c",
    "path": "research/math-fleet/workers/w843/research/zero-distribution-split/Reduction.lean",
    "sha256": "e3a56a2408f0c4d82fb61bdc346e5516e81fe15f14b1aa40086c32fbaf1f7d03"
  },
  "b": {
    "commit": "a5f863bc65d6400b0ad7d5b9489ef3e379c71286",
    "path": "research/math-fleet/workers/w843/research/exponent-pair-components/BProcess.lean",
    "sha256": "754ced96b2c831ed69d877550d6ce7384113d038a4706d9535ebef212024bce5"
  },
  "critical": {
    "commit": "a5f863bc65d6400b0ad7d5b9489ef3e379c71286",
    "path": "research/math-fleet/workers/w843/research/exponent-pair-components/CriticalLineOfB.lean",
    "sha256": "7c180f49dc1c50e38a7689191de8b7028d6f38caed655d66c3a5e614ae51e095"
  }
};
const sources={};
for(const [name,pin] of Object.entries(pins)){
  const text=execFileSync('git',['-C',repository,'show',pin.commit+':'+pin.path],{encoding:'utf8',maxBuffer:2*1024*1024});
  if(hash(text)!==pin.sha256)throw Error('source identity mismatch '+name);
  sources[name]=text;
}
const shape="namespace Fleet687.Analytic\nopen Filter Topology\nopen scoped FourierTransform NNReal\n\n/-- Reflection for growth exponents of smooth dyadic exponential sums.\nThe phase is asymptotic, to every fixed derivative order and along every\nchoice of points of [1,2], to the model with derivative u^(-σ). -/\ndef FourierBProcess : Prop :=\n  let interval : Set ℝ := Set.Icc 1 2\n  let bound : ℝ≥0 → ℝ → Prop := fun α β =>\n    ∀ (N T : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (a b : ℕ → ℕ),\n      (∀ i, 1 ≤ N i) → (∀ i, 1 ≤ T i) →\n      Tendsto (fun i => ‖T i‖) atTop atTop →\n      (∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - (α:ℝ)‖) atTop (𝓝 0) ∧\n        ∀ᶠ i in atTop, N i = T i ^ e i) →\n      ((∀ i, ContDiffOn ℝ ∞ (F i) interval) ∧\n        ∃ σ : ℝ, 0 < σ ∧ ∀ p : ℕ, ∀ u : ℕ → interval,\n          Tendsto (fun i =>\n            ‖iteratedDerivWithin (p+1) (F i) interval (u i) -\n              iteratedDerivWithin p (fun x : ℝ => x ^ (-σ)) interval (u i)‖)\n            atTop (𝓝 0)) →\n      (∀ i, N i ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ 2 * N i) →\n      ∃ e : ℕ → ℝ, Tendsto (fun i => ‖e i - β‖) atTop (𝓝 0) ∧\n        Asymptotics.IsBigO atTop\n          (fun i => ∑ n ∈ Finset.Icc (a i) (b i),\n            (𝐞 (T i * F i ((n : ℝ) / N i)) : ℂ))\n          (fun i => T i ^ e i)\n  ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∀ {B : ℝ},\n    bound (1-α) B → bound α ((α:ℝ)-1/2+B)\n\nend Fleet687.Analytic\n";
const packet=packetFiles(sources.reduction,sources.remainder,sources.strip,sources.density,sources.zero,shape,stockConventions(sources.b).source,stockConventions(sources.critical).source);
const parentCast = "  have x₀ : 0 < x := by exact_mod_cast (show 0 < n by omega)";
if (packet.Reduction.split(parentCast).length !== 2 || packet.H4.split("export Ç (ŕ)").length !== 2) throw Error("unexpected source of the root elaboration repairs");
packet.Reduction = "/-\nCopyright 2026 The Formal Conjectures Authors.\n\nLicensed under the Apache License, Version 2.0 (the \"License\");\nyou may not use this file except in compliance with the License.\nYou may obtain a copy of the License at\n\n    https://www.apache.org/licenses/LICENSE-2.0\n\nUnless required by applicable law or agreed to in writing, software\ndistributed under the License is distributed on an \"AS IS\" BASIS,\nWITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.\nSee the License for the specific language governing permissions and\nlimitations under the License.\n-/\n" + packet.Reduction.replace(parentCast, "  have x₀ : 0 < x := by\n    change (0 : ℝ) < (n : ℝ)\n    exact_mod_cast (show 0 < n by omega)");
packet.H4 = packet.H4.replace("export Ç (ŕ)", "export _root_.Fleet687.ZeroFreeRegion.Ç (ŕ)");
const expected={
  "Reduction": {
    "bytes": 8361,
    "sha256": "7bc180ef7c9a51bdaa8c9cdb8df80011370f6d9c5b0dae8edbb66e15cc0e8490",
    "path": "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean"
  },
  "H1": {
    "bytes": 106761,
    "sha256": "f26e81a4551b3437d0d2be0795a4102aea47351296870687779a86dfc42eee02",
    "path": "proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H1.lean"
  },
  "H2": {
    "bytes": 486675,
    "sha256": "d3bb42ef21d02ec7fd5491c52be86ac1fb051a86bc578c389912593634d3a54c",
    "path": "proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H2.lean"
  },
  "H3": {
    "bytes": 492186,
    "sha256": "fef25ef2e76203b7ce27707c3051c38a8b9fc690ee87a01edfcc5e42313a0116",
    "path": "proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H3.lean"
  },
  "H4": {
    "bytes": 471138,
    "sha256": "ef1dc5f9bae5293386ef7ee6c2ba9754cf2073bdb621e313259c940fa1f14079",
    "path": "proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4.lean"
  }
};
for(const [key,src] of Object.entries(packet)){
  if(hash(src)!==expected[key].sha256||Buffer.byteLength(src)!==expected[key].bytes)throw Error(key);
  writeFileSync(join(out,key+'.lean'),src);
}
console.log(JSON.stringify(expected));
