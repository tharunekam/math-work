import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

function criticalAssembler(source) {
  function piece(begin,end,offset=0){const l=source.indexOf(begin,offset),r=source.indexOf(end,l+1);if(l<0||r<=l)throw Error('missing source region '+begin);return source.slice(l,r)}
  function one(body,a,b){const first=body.indexOf(a);if(first<0||body.indexOf(a,first+1)>=0)throw Error('ambiguous binding '+a);return body.replace(a,b)}
  const prefix=source.slice(0,source.indexOf('\nsection\nnamespace Ä'));
  const opens=prefix.split('\n').filter(l=>l.startsWith('open ')).join('\n');
  const tools=piece('lemma ai0 (a:ℕ → ℝ)','lemma ach {τ:ℝ}');
  const a=source.indexOf('lemma ach {τ:ℝ}'),dn=source.indexOf('lemma ade {t:ℝ}',a);
  let rest=piece('lemma ach {τ:ℝ}','lemma ade {t:ℝ}',a);
  rest=rest.replace('lemma ach {τ:ℝ}', 'lemma w843_dirichlet {K τ:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K)');
  rest=one(rest,'   45*τ*(Ī 2 N+1):=by','   (K*(τ^5)^((1351:ℝ)/8200))*(Ī 2 N+1):=by\n set amp : ℝ := K*(τ^5)^((1351:ℝ)/8200)\n have K₀ : 0 ≤ K := by linarith\n have amp₀ : 0 ≤ amp := by dsimp only [amp]; positivity');
  rest=one(rest,'  intro j\n  set G', '  intro j\n  set G');
  rest=rest.replaceAll('45*τ','amp');
  const fa=rest.indexOf('  have F:∀ m,p ≤ m'),fb=rest.indexOf('  have:=𝓼 ',fa);
  if(fa<0||fb<fa)throw Error('Abel summation anchor');
  rest=rest.slice(0,fa)+`  have cfacts := ἢ Y
  have cpos : 0 < c := by simpa only [hc] using cfacts.1
  have c₁ : 1 ≤ c := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   linarith [cfacts.2.2.2.2]
  have upper : (p:ℝ) ≤ 256*c^2 := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   have sq := pow_le_pow_left₀ (show 0 ≤ τ^5/8 by positivity) hsmall 2
   nlinarith [show τ^10 = (τ^5)^2 by ring, sq_nonneg c]
  have power : c^((1351:ℝ)/8200) ≤ (τ^5)^((1351:ℝ)/8200) := by
   apply Real.rpow_le_rpow cpos.le _ (by norm_num)
   simpa only [hc] using cfacts.2.1
  have F : ∀ m, p ≤ m → m ≤ q → ‖∑ n ∈ Icc p m, æ (-Ý c n)‖ ≤ å p * amp := by
   intro m lower upperM
   have conjugate : ∑ n ∈ Icc p m, æ (-Ý c n) = (Ø ℂ) (∑ n ∈ Icc p m, æ (Ý c n)) := by
    rw [Ἔ]
    exact û rfl (fun n _ ↦ Θ _)
   rw [conjugate, Ἂ]
   calc
    _ ≤ K*å p*c^((1351:ℝ)/8200) := estimate c p m c₁ B lower (by omega) upper
    _ ≤ K*å p*(τ^5)^((1351:ℝ)/8200) :=
      mul_le_mul_of_nonneg_left power (mul_nonneg K₀ (Real.sqrt_nonneg _))
    _ = å p * amp := by dsimp only [amp]; ring
`+rest.slice(fb);
  const ca=rest.indexOf('  rw[Ὶ (by positivity),Ὶ (by norm_num),ϰ X.le]'),ce=rest.indexOf(' calc ∑ j∈Ó ',ca);
  if(ca<0||ce<ca)throw Error('terminal scalar comparison');
  rest=rest.slice(0,ca)+`  have cancel : 1/å p*(å p*amp) = amp := by field_simp
  exact cancel.le
`+rest.slice(ce);
  let zeta=piece('lemma ade {t:ℝ}','lemma agn {t:ℝ}',dn);
  zeta=zeta.replace('lemma ade {t:ℝ}','lemma w843_truncated_zeta {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K)');
  zeta=zeta.replaceAll('45*t^((5:ℕ)⁻¹:ℝ)','K*t^((1351:ℝ)/8200)').replaceAll('45*τ','K*t^((1351:ℝ)/8200)');
  zeta=one(zeta,'  apply ach F\n  have:(2:ℝ)*τ^10=2*t^2:=by rw[ ←  j]; ring\n  rw[this]; linarith',`  have lim : (N:ℝ) ≤ 2*τ^10 := by
   have : (2:ℝ)*τ^10 = 2*t^2 := by rw [← j]; ring
   rw [this]; linarith
  simpa only [j] using w843_dirichlet Kpos estimate F lim`);
  zeta=one(zeta,' have K:t ≤ å N:=by',' have base_le_root:t ≤ å N:=by');
  zeta=one(zeta,'   exact Ἴ q K\n','   exact Ἴ q base_le_root\n');
  let tail=piece('lemma agn {t:ℝ}','\nend É',dn);
  tail=tail.replace('lemma agn {t:ℝ}','lemma w843_zeta_log_bound {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K)');
  tail=tail.replace('200*t^((5:ℕ)⁻¹:ℝ)','(4*K+6)*t^((1351:ℝ)/8200)').replace('have h:=ade D','have h:=w843_truncated_zeta Kpos estimate D');
  const tEnd=tail.indexOf(' have K:1 ≤ t^((5:ℕ)⁻¹:ℝ)');if(tEnd<0)throw Error('zeta polylog closing');
  tail=tail.slice(0,tEnd)+` have p₁ : 1 ≤ t^((1351:ℝ)/8200) := Real.one_le_rpow (by linarith) (by norm_num)
 have K₀ : 0 ≤ K := by linarith
 have main₁ : 1 ≤ t^((1351:ℝ)/8200)*Ñ t :=
  one_le_mul_of_one_le_of_one_le p₁ (by linarith)
 calc
  _ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1)+6 := h
  _ ≤ K*t^((1351:ℝ)/8200)*(4*Ñ t)+6 := by gcongr
  _ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t := by nlinarith

`;
  return `import AllScales

${opens}

noncomputable section
namespace É
open Complex Finset Filter Metric Topology MeasureTheory
open scoped Real

/-- The dyadic estimate supplied by the two classical exponent pairs and the low-frequency lemmas. -/
def W843DyadicBound (K : ℝ) : Prop :=
  ∀ (T : ℝ) (P m : ℕ), 1 ≤ T → 1 ≤ P → P ≤ m → m < 2*P → (P:ℝ) ≤ 256*T^2 →
   ‖∑ n ∈ Icc P m, æ (Ý T n)‖ ≤ K*Real.sqrt (P:ℝ)*T^((1351:ℝ)/8200)

theorem w843_dyadic_exists : ∃ K : ℝ, 1 ≤ K ∧ W843DyadicBound K := by
 have h := Fleet687.ClassicalPairs.all_scales (ε := (1:ℝ)/8200) (by norm_num)
 have e : (27:ℝ)/164 + 1/8200 = 1351/8200 := by norm_num
 simpa only [W843DyadicBound, e] using h

${tools}${rest}${zeta}${tail}
end É
end
`;
}

function globalCritical(base) {
 const pos=base.indexOf('lemma ah2:∃ K:ℝ'),end=base.indexOf('lemma akl {Y:ℝ}',pos);if(pos<0||end<pos)throw Error('source compact extension missing');
 let proof=base.slice(pos,end).trimEnd().replace('lemma ah2:','lemma w843_critical_33_200:').replace(' have J:',` obtain ⟨K, Kpos, estimate⟩ := w843_dyadic_exists
 have K₀ : 0 ≤ K := by linarith
 have coeff : 0 ≤ 4*K+6 := by linarith
 have J:`).replace('have h:=agn D','have h:=w843_zeta_log_bound Kpos estimate D');
 proof=proof.replaceAll('8000','(4100*(4*K+6))').replaceAll('40*t','4100*t').replaceAll('(1:ℝ)/40','(1:ℝ)/4100').replaceAll('1/40','1/4100').replaceAll('(9:ℝ)/40','(33:ℝ)/200').replaceAll('((5:ℕ)⁻¹:ℝ)','((1351:ℝ)/8200)').replaceAll('200*t^','(4*K+6)*t^');
 return proof;
}

function densityTail(base) {
 const aliasRegion=base.slice(0,base.indexOf('\nsection\nnamespace Ä'));
 const opens=aliasRegion.split('\n').filter(l=>l.startsWith('open ')).join('\n');
 const dyadicStart=base.indexOf('lemma ᾙ {τ:ℝ}');
 const dyadicEnd=base.indexOf('lemma ai0 (a:ℕ → ℝ)',dyadicStart);
 if(dyadicStart<0 || dyadicEnd<=dyadicStart) throw Error('canonical dyadic estimate not found');
 const dyadic=base.slice(dyadicStart,dyadicEnd);
 if(hash(dyadic)!=='3a87660967e4762cd7cfcdd055644410fae78bb51533db818f430fab1948ec23') throw Error('canonical dyadic estimate has changed');
 const dyadicSection='section\nnamespace É\nopen Complex Finset Filter Topology\nopen scoped Real\n'+dyadic+'end É\nend\n\n';
 const wa=base.indexOf('def W843Density'),we=base.indexOf('\nend È\nend\nsection',wa);
 const ta=base.indexOf('namespace É\nopen Complex MeasureTheory Set Metric\nopen scoped Real\nlemma aci');
 if(wa<0||we<wa||ta<we)throw Error('scope split failed');
 let body=base.slice(ta);
 const ca=body.indexOf('lemma ah2:∃ K:ℝ'),ce=body.indexOf('lemma akl {Y:ℝ}',ca);
 const end=body.indexOf('\nend É\nnamespace É\ndef alu',ce);
 if(ca<0||ce<ca||end<ce)throw Error('density specialization scope missing');
 let middle='lemma ah2 : ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ,\n  ‖Î ((1/2:ℂ)+t*I)‖ ≤ K*(|t|+3)^((33:ℝ)/200) := w843_critical_33_200\n'+body.slice(ce,end);
 const numerals=[[[9,40],[33,200]],[[9,20],[33,100]],[[29,20],[133,100]],[[29,10],[133,50]],[[29,5],[133,25]]];
 const counts={};for(const [[n,d],[nn,dd]] of numerals)for(const typed of [true,false]){
  const lhs=typed?'('+n+':ℝ)/'+d:n+'/'+d,rhs=typed?'('+nn+':ℝ)/'+dd:nn+'/'+dd;
  middle=middle.replaceAll(lhs,(m,i,s)=>{if((i>0&&/[0-9]/.test(s[i-1]))||(i+m.length<s.length&&/[0-9]/.test(s[i+m.length])))return m;counts[lhs]=(counts[lhs]??0)+1;return rhs});
 }
 body=body.slice(0,ca)+middle+body.slice(end);
 return 'import CriticalLine\n\n'+opens+'\n\n'+dyadicSection+'section\nnamespace È\nopen Complex Real Filter Finset\n\n'+base.slice(wa,we)+'\nend È\nend\n\nsection\n'+body+'\n#print axioms É.w843_density_exact\n#print axioms È.w843_window\n#print axioms Ì.ao5\n#print axioms Â.ar6\n';
}

const [original, outputDirectory] = process.argv.slice(2);
const hash = s => createHash('sha256').update(s).digest('hex');
const originalBytes = readFileSync(original);
const source = originalBytes.toString('utf8');
const git = createHash('sha1').update('blob ' + originalBytes.length + '\0').update(originalBytes).digest('hex');
if (git !== '1ed0f3d4a093f1457941130b286ca4496f2b0c12') throw Error('canonical source mismatch');
const windowBuilder = fileURLToPath(new URL('../../density-windows/build.mjs', import.meta.url));
const baselinePath = join(outputDirectory, 'VariableWindowInput.lean');
const provenance = JSON.parse(execFileSync(process.execPath, [windowBuilder, original, baselinePath], {encoding:'utf8'}));
const baseline = readFileSync(baselinePath,'utf8');
const critical = criticalAssembler(source).replace('\nend É\nend\n',
  '\n'+globalCritical(source)+'\n\n#print axioms w843_dyadic_exists\n#print axioms w843_dirichlet\n#print axioms w843_truncated_zeta\n#print axioms w843_zeta_log_bound\n#print axioms w843_critical_33_200\n\nend É\nend\n');
const tail = densityTail(baseline);
const expected = {'CriticalLine.lean':'45f59da4032eb2c4fc8786f7d39d75b64aa8d46295a2bbcedbc5f6f669030ecd',
                  'DensityTail.lean':'d92e00c4eecd6f1b981525db1b72a70c48cda8d664f78fb43aff59578b36aeb0'};
for (const [name, contents] of Object.entries({'CriticalLine.lean':critical,'DensityTail.lean':tail})) {
  if (hash(contents) !== expected[name]) throw Error('source digest mismatch '+name);
  writeFileSync(join(outputDirectory,name),contents);
}
console.log(JSON.stringify({original:git,baseline:provenance.generated_sha256,outputs:expected}));
