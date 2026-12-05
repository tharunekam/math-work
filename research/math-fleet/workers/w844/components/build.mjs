// Rebuild the selected leaf certificates from the full exact endpoint candidate.
import fs from 'node:fs';
import {decls} from '../direct/assemble.mjs';

function splitLarge(source, parse, n) {
  const sortStart = source.indexOf('section\nopen H2TargetOrd\nnoncomputable def incFrom');
  if (sortStart < 0) throw Error('Missing the original prime-list ordering proofs');
  const sortEnd = source.indexOf('\nend\n', sortStart) + '\nend\n'.length;
  const ordering = source.slice(sortStart, sortEnd)
    .replace('open H2TargetOrd\n', 'open H2TargetOrd\nnamespace W844Order\n')
    .replace(/\nend\n$/, '\nend W844Order\nend\n');
  const following = source.slice(sortEnd).replaceAll('section\n', 'section\nopen W844Order\n');
  source = source.slice(0, sortStart) + ordering + following;
  const defs=parse(source), dict=new Map(defs.map(d=>[d.key,d])), by=new Map;
  for(const d of defs){if(!by.has(d.name))by.set(d.name,[]);by.get(d.name).push(d);}
  function slice(roots) {
    const pending=roots.concat(defs.filter(d=>d.name.startsWith('inst_')).map(d=>d.key));
    const picked=new Set;
    while(pending.length){const key=pending.pop();if(picked.has(key))continue;const d=dict.get(key);if(!d)throw Error('missing '+key);picked.add(key);
      let t=d.body;for(const m of d.body.matchAll(/\b(H[12][a-zA-Z0-9_]+|W844[a-zA-Z0-9]+)\.([\p{L}_][\p{L}\p{N}_'!?]*)/gu)){const k=m[1]+'.'+m[2];if(dict.has(k)){pending.push(k);t=t.replaceAll(m[0],' ');}}
      const opened=new Set([d.ns,...d.ctx.split(/\s+/)]);for(const w of t.match(/[\p{L}_][\p{L}\p{N}_'!?]*/gu)||[])for(const e of by.get(w)||[])if(opened.has(e.ns))pending.push(e.key);
    }
    let namespace='',last='',out='';const available=new Set();for(const d of defs){if(!picked.has(d.key))continue;const opens=d.ctx.split('\n').filter(s=>s.startsWith('open ')).map(s=>s.split(/\s+/).filter(v=>!/^H[12]|^W844/.test(v)||available.has(v)).join(' ')).filter(s=>s!=='open').join('\n');const sig=d.ns+'|'+opens;if(sig!==last){if(last)out+='end '+namespace+'\nend\n\n';out+='section\n'+(opens?opens+'\n':'')+'namespace '+d.ns+'\n';last=sig;namespace=d.ns;}out+=d.body+'\n';available.add(d.ns);}return out+'end '+namespace+'\nend\n';
  }
  const id='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H'+n, red=id+'.R1', ns='OMA.R_'+red.replaceAll('.','_');
  const ancestor='OMA.R_'+id.slice(0,id.lastIndexOf('.H')).replaceAll('.','_')+'.H'+n;
  const seq= 'W844Large'+n, num=n===4?2:1, cn='H2CatI'+num;
  const X=n===4?30110134441897:11092009835083,Y=n===4?31110:22301,K=n===4?5487271:3330467,R=n===4?2343:1825;
  const Q=n===4?714256494025:272207163267, C=n===4?-97253575919:-36839395577, M=n===4?68956720395337:69840251666854, sm=n===4?-89364235833:-67015864009;
  const identity=dict.get('H2Target.identity'+num).body, A=Number(identity.match(/remaining .*? = (\d+) :=/)[1]), D=A-sm, mod=70368744177663;
  const stdQ=`(∑ p ∈ (Ico (${Y}+1) ${K}).filter Nat.Prime, (Nat.primeCounting (${X}/p) : ℤ))`;
  const inner=`fun r => ∑ j ∈ (Icc 1 ${Y}).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < ${Y}+1),\n      if ${Y} < j*r then moebius j * (((Icc 1 (${X}/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0`;
  const stdM=`(∑ r ∈ (Ico 17 ${R}).filter Nat.Prime, inner r)`,stdC=`(∑ r ∈ (Icc ${R} ${Y}).filter Nat.Prime, inner r)`;
  const IM=`H2Finish.mid ${X} ${Y} ${R}`,IC=`(∑ r ∈ H2EasyI.Sset ${R} ${Y}, H2Lmo.Inner r (${Y}+1) ${Y} ${X})`;
  const imports=source.split('\n').filter(x=>x.startsWith('import Mathlib.')).join('\n'),credit=`-- Credit: @tharunekam computed the absolute prime-count certificates.\n-- The segmented sieve and modular identities are due to @tushargupta-hy\n-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction\n-- for the counterexample found by Khai-Hoan Nguyen-Dang.\n`;
  const bound=source.split('theorem OMA.solution').at(-1).match(/  change ([^\n]+)/)[1];
  const redBody=`import OMAReductions.R_${id.slice(0,id.lastIndexOf('.H')).replaceAll('.','_')}\n${imports}\n\n${credit}\nnamespace ${ns}\nopen Finset ArithmeticFunction\n\n/-- Quotient contribution in the prime-counting formula. -/\ndef H1 : Prop := ${stdQ} = ${Q}\n\n/-- Contribution from the large prime factors of special leaves. -/\ndef H2 : Prop :=\n  let inner : ℕ → ℤ := ${inner}\n  ${stdC} = (${C} : ℤ)\n\n/-- Residue of the middle special-leaf contribution. -/\ndef H3 : Prop :=\n  let inner : ℕ → ℤ := ${inner}\n  ${stdM} % ${mod} = ${M}\n\n/-- The ordinary leaves and the contributions from prime factors below 17. -/\ndef H4 : Prop :=\n  let inner : ℕ → ℤ := ${inner}\n  ((Nat.primeCounting ${X} : ℤ) + ${stdQ} + ${stdM} + ${stdC}) % ${mod} = ${D}\n\ntheorem main : H1 → H2 → H3 → H4 → ${ancestor} := by\n  intro hq hc hm hid\n  let inner : ℕ → ℤ := ${inner}\n  let q := ${stdQ}\n  let c := ${stdC}\n  let m := ${stdM}\n  change q = ${Q} at hq\n  change c = (${C} : ℤ) at hc\n  change m % ${mod} = ${M} at hm\n  change ((Nat.primeCounting ${X} : ℤ) + q + m + c) % ${mod} = ${D} at hid\n  have hb : Nat.primeCounting ${X} ≤ ${X}+1 := by apply Nat.count_le\n  change ${bound}\n  omega\n\nend ${ns}\n`;
  const small=dict.get(seq+'.spec_res').body.split(' := by\n')[1].split('  rw [H2Finish.parts')[0];
  const last=`theorem OMA.solution : ${ns}.H4 := by\n  change ((Nat.primeCounting ${X} : ℤ) + ${stdQ} + ${IM} + ${IC}) % ${mod} = ${D}\n  have hid := H2Target.identity${num}\n  unfold H2Target.remaining at hid\n  rw [H2Finish.parts (x := ${X}) (y := ${Y}) (Re := ${R}) (by decide) (by decide)] at hid\n${small}  unfold Int.ModEq at hsm\n  omega\n`;
  const body=[`exact ${seq}.quotient`,`exact ${cn}.catI_exact`,`exact ${seq}.middle`];
  const roots=[[seq+'.quotient'],[cn+'.catI_exact'],[seq+'.middle'],['H2Target.identity'+num,'H2Finish.parts','H2Finish.small',...['2','3','5','7','11','13'].map(r=>'H2Levels.inner'+num+'_'+r)]];
  const result={['reductions/'+red+'.lean']:redBody};
  for(let i=0;i<4;i++){const pre=`import OMAReductions.R_${red.replaceAll('.','_')}\n${imports}\n\n${credit}\n`;const end=i<3?`theorem OMA.solution : ${ns}.H${i+1} := by\n  ${body[i]}\n`:'open Finset H2Lmo H2Levels\n'+last;result['proofs/'+red+'.H'+(i+1)+'.lean']=pre+slice(roots[i])+'\n'+end;}
  return result;
}

const n=Number(process.argv[2]);
if(n!==3&&n!==4)throw Error('choose one of the two large prime-count endpoints');
const id='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H'+n;
const file=new URL('../proofs/'+id+'.lean',import.meta.url);
for(const [name,source] of Object.entries(splitLarge(fs.readFileSync(file,'utf8'),decls,n))){
  const destination=new URL(name,import.meta.url);
  fs.mkdirSync(new URL('./',destination),{recursive:true});
  fs.writeFileSync(destination,source);
}
