import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

function tuneDensity(source, denominator) {
  if (!Number.isSafeInteger(denominator) || denominator < 40 || denominator > 1000000) throw Error("Choose a positive admitted denominator between 40 and one million.");
  const gcd=(x,y)=>y===0?x:gcd(y,x%y);
  function reduced(n,d){const k=gcd(n,d);return [n/k,d/k]}
  const D=denominator, a=reduced(D+5,5*D), b=reduced(2*D+10,5*D), c=reduced(7*D+10,5*D), A=reduced(14*D+20,5*D), twice=reduced(28*D+40,5*D);
  const first=source.indexOf('lemma ah2:∃ K:ℝ'),last=source.indexOf('\nend É\nnamespace É\ndef alu',first);
  const boundary=source.indexOf('lemma akl {Y:ℝ}',first);
  if(first<0||boundary<first||last<boundary||source.indexOf('lemma ah2:∃ K:ℝ',first+1)>=0)throw Error('canonical density block boundaries differ');
  const counts={};
  function replaceCoefficients(s, old, val, counts){let n=0;const out=s.replaceAll(old,(match,at,src)=>{if((at>0&&/[0-9]/.test(src[at-1]))||(/[0-9]$/.test(match)&&at+match.length<src.length&&/[0-9]/.test(src[at+match.length])))return match;n++;return val;});if(n)counts[old]=n;return out;}
  function edit(s,old,val){return replaceCoefficients(s,old,val,counts);}
  let front=source.slice(first,boundary);
  for(const [old,val] of [['8000',String(200*D)],['40*t',D+'*t'],['(1:ℝ)/40','(1:ℝ)/'+D],['1/40','1/'+D]])front=edit(front,old,val);
  let chain=front+source.slice(boundary,last);
  const ratios=[[[9,40],a],[[9,20],b],[[29,20],c],[[29,10],A],[[29,5],twice]];
  for(const [[n,d],[nn,dd]] of ratios) {
    const annotated='('+n+':ℝ)/'+d;
    if (chain.includes(annotated))chain=edit(chain,annotated,'('+nn+':ℝ)/'+dd);
    const plain=n+'/'+d;
    if (chain.includes(plain))chain=edit(chain,plain,nn+'/'+dd);
  }
  return {source:source.slice(0,first)+chain+source.slice(last),counts,denominator:D,fractions:{critical:a,square:b,mean:c,density:A,twice_density:twice}};
}

function addCriticalLineReduction(baseline, tuned) {
  const base=baseline.split('\n'), output=tuned.split('\n');
  const names=['akl','ah3','ah4','aoj','akp','aer','aks','aes','w843_density_exact'];
  const depends=new Set(['ah3','akp','aer','aks','w843_density_exact']);
  const pad='w843_subconvex_';
  const globalName=n=>n==='w843_density_exact'?'w843_density_of_critical':pad+n;
  function span(lines,name) {
    const matches=lines.flatMap((line,i)=>new RegExp('^lemma '+name+'(?=[: ])').test(line)?[i]:[]);
    if(matches.length!==1)throw Error('expected one source declaration '+name);
    const start=matches[0];let end=start+1;
    while(end<lines.length&&!/^(lemma |end\b|namespace |def |theorem |set_option |private )/.test(lines[end]))end++;
    return {start,end};
  }
  const replacements=[[[9,40],[4,25]],[[9,20],[8,25]],[[29,20],[33,25]],[[29,10],[66,25]],[[29,5],[132,25]]];
  const counts={};
  for(const name of names) {
    const original=span(base,name), insertion=span(output,name);
    let proof=base.slice(original.start,original.end).join('\n').trimEnd();
    for(const [[n,d],[nn,dd]] of replacements) {
      for(const typed of [true,false]){
        const lhs=typed?'('+n+':ℝ)/'+d:n+'/'+d,rhs=typed?'('+nn+':ℝ)/'+dd:nn+'/'+dd;
        proof=proof.replaceAll(lhs,(m,i,s)=>{
          if(i>0&&/[0-9]/.test(s[i-1]))return m;
          if(i+m.length<s.length&&/[0-9]/.test(s[i+m.length]))return m;
          counts[lhs]=(counts[lhs]??0)+1;
          return rhs;
        });
      }
    }
    const line=proof.indexOf('\n');const header=proof.slice(0,line);let rest=proof.slice(line);
    const binder=depends.has(name)?' (critical : W843CriticalFourTwentyFifths)':'';
    const head=header.replace('lemma '+name,'lemma '+globalName(name)+binder);
    for(const call of names) {
      rest=rest.replace(new RegExp('\\b'+call+'\\b','g'),globalName(call)+(depends.has(call)?' critical':''));
    }
    rest=rest.replace(/:=ah2\b/g,':=critical');
    let note='';
    if(name==='akl')note=`/-- A global zeta bound on the critical line with real exponent four twenty-fifths. -/
def W843CriticalFourTwentyFifths : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
    ‖Î ((1/2 : ℂ) + t * I)‖ ≤ K * (|t| + 3)^((4 : ℝ)/25)

`;
    const opts=base[original.start-1].startsWith('set_option ')?base[original.start-1]+'\n':'';
    output.splice(insertion.end,0,'',...((note+opts+head+rest+'\n').split('\n')));
  }
  return {source:output.join('\n'),counts};
}

const [original, output] = process.argv.slice(2);
if (!original || !output) throw Error('Usage: node build.mjs canonical-proof.lean InghamInput.lean');
const scratch = mkdtempSync(join(tmpdir(), 'w843-density-'));
try {
  const producer = fileURLToPath(new URL('../density-windows/build.mjs', import.meta.url));
  const baselineFile = join(scratch, 'baseline.lean');
  const prior = JSON.parse(execFileSync(process.execPath, [producer, original, baselineFile], { encoding: 'utf8' }));
  const baseline = readFileSync(baselineFile, 'utf8');
  const hash = s => createHash('sha256').update(s).digest('hex');
  if (hash(baseline) !== 'a5658573f495960addab371d7d2bd8ce3af2830f949f1682066cb23f77661e86') throw Error('Baseline differs.');
  if (tuneDensity(baseline, 40).source !== baseline) throw Error('Identical coefficients must reproduce the reference source.');
  const tuned = tuneDensity(baseline, 1000);
  const derived = addCriticalLineReduction(baseline, tuned.source);
  const pin = '4afb1aa11ec9a32cf02329722447d713d264e4cea196829333e554aa1131ab1e';
  if (hash(derived.source) !== pin) throw Error('Derived source differs.');
  writeFileSync(output, derived.source);
  console.log(JSON.stringify({ canonical_git: prior.git, canonical_sha256: prior.original_sha256,
    baseline_sha256: hash(baseline), tuned_sha256: hash(tuned.source), sha256: pin,
    generated_bytes: Buffer.byteLength(derived.source), coefficient_edits: tuned.counts,
    conditional_coefficient_edits: derived.counts, ratios: tuned.fractions }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
