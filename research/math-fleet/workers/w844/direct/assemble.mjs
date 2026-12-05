// Rebuild the direct original H4 from the four separate accepted-target candidates.
// Sources at c8838f9bb739267fa964aa6bb41c7bf77e3a4b31, in dependency order.
import fs from 'node:fs';
import {pathToFileURL} from 'node:url';

export function decls(source){
 const ls=source.split('\n'),ds=[];let ns='',ctx='',upper=0;
 const rx=/^(?:(?:private|noncomputable|protected|unsafe|partial|nonrec) )*(?:def|theorem|lemma|abbrev|structure|class|inductive)\s+([\p{L}_][\p{L}\p{N}_'!?]*)/u;
 const finish=(i)=>{if(ds.length>upper)ds.at(-1).body=ls.slice(ds.at(-1).j,i).join('\n').trimEnd();};
 for(let i=0;i<ls.length;i++){const l=ls[i];if(l.startsWith('namespace ')){ns=l.slice(10);upper=ds.length;let j=i-1;while(j>=0&&!/^section\s*$/.test(ls[j])&&!/^end\b/.test(ls[j]))j--;ctx=ls.slice(j+1,i).join('\n');continue;}if(ns&&l==='end '+ns){finish(i);ns='';continue;}if(!ns)continue;
 if(l.startsWith('open ')){ctx+='\n'+l;continue;}
 const m=l.match(rx);if(!m&&!l.startsWith('instance '))continue;let j=i;while(j>0&&/^(set_option|@\[)/.test(ls[j-1]))j--;
 finish(j);const name=m?m[1]:'inst_'+(l.includes('Surv')?'surv':'lv');ds.push({key:ns+'.'+name,ns,name,ctx,i,j,body:''});}
 return ds;}

export function direct(sources, parse, options={}) {
 const all=new Map(),byName=new Map();
 for(const source of sources)for(const d of parse(source)){
  const previous=all.get(d.key);
  if(previous){
   if(previous.ctx!==d.ctx||previous.body!==d.body)throw Error('inconsistent donor declaration '+d.key);
   continue;
  }
  all.set(d.key,d);
  if(!byName.has(d.name))byName.set(d.name,[]);
  byName.get(d.name).push(d);
 }
 const retained=new Map(),roots=['W844T4.endpoint','W844T5.endpoint','W844T6.endpoint','W844Large3.endpoint','W844Large4.endpoint','H2SegT.inst_surv','H1P2E.inst_lv'];
 for(const d of all.values())if(d.name.startsWith('inst_')||/^(?:structure|class|inductive)\s/.test(d.body))roots.push(d.key);
 const q=roots.map(k=>all.get(k));function identifierTokens(s){return s.match(/[\p{L}_][\p{L}\p{N}_'!?]*/gu)||[];}
 while(q.length){const d=q.pop();if(!d||retained.has(d.key))continue;retained.set(d.key,d);let b=d.body;
  for(const v of d.body.matchAll(/\b(H[12][a-zA-Z0-9_]+|W844[a-zA-Z0-9]+)\.([\p{L}_][\p{L}\p{N}_'!?]*)/gu)){const e=all.get(v[1]+'.'+v[2]);if(e){q.push(e);b=b.replaceAll(v[0],' ');}}
  const ctx=new Set([...d.ctx.split(/\s+/),d.ns]);for(const name of identifierTokens(b))for(const e of byName.get(name)||[])if(ctx.has(e.ns))q.push(e);
 }
 const nsY={W844T4:3036,W844T5:5894,W844T6:8218,W844Large3:22301,W844Large4:31110};
 const nsRe={W844T4:410,W844T5:673,W844T6:864,W844Large3:1825,W844Large4:2343};
 const root='W844Large4',names=new Set(),parts=[];let last='';
 const maxML=JSON.parse(all.get(root+'.MLm').body.split(':=')[1].trim());
 function convert(d) {let t=d.body;
  if(nsY[d.ns]&&['PLm','NLm','RLm','MLm'].includes(d.name)){const k=d.name,y=nsY[d.ns];
   if(k==='PLm'||k==='NLm'){if(d.ns===root){const v=BigInt(t.split(':=')[1].trim());t=`def ${k} : ℕ := 0x${v.toString(16)}`;}else t=`def ${k} : ℕ := ${root}.${k} % 2^${y+1}`;}
   if(k==='RLm')t=`def RLm : ℕ := 2 * ((2^${2*Math.floor((y+1)/2)} - 1) / 3)`;
   if(k==='MLm'&&d.ns!==root){const n=maxML.filter(p=>p<nsRe[d.ns]).length;t=`def MLm : List ℕ := ${root}.MLm.take ${n}`;}
  }
  if(nsY[d.ns]&&d.name==='advance')t=t.replace('(a n t : ℕ) (u v : V)','{a : ℕ} (n t : ℕ) {u v : V}');
  if(nsY[d.ns]&&/^(state|p)\d+$/.test(d.name))t=t.replace(/:= advance (\d+) (\d+) (\d+) \(\d+,\d+\) \(\d+,\d+\) (\w+)/,':= advance $2 $3 $4');
  if(nsY[d.ns]&&d.name==='advM')t=t.replace('(a S W n : ℕ) (b c d : ℤ)','{a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ)');
  if(nsY[d.ns]&&/^m\d+$/.test(d.name))t=t.replace(/:= advM (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (m\d+)/,':= advM $2 $3 $4 $6 $8');
  if(/^H2EI[12]$/.test(d.ns)&&d.name==='adv')t=t.replace('(d g a b : ℕ) (u v : ℕ × ℕ)','(d g : ℕ) {a b : ℕ} {u v : ℕ × ℕ}');
  if(/^H2EI[12]$/.test(d.ns)&&/^q\d+_\d+$/.test(d.name))t=t.replace(/:= adv (\d+) (\d+) \d+ \d+ \(\d+,\d+\) \(\d+,\d+\) /,':= adv $1 $2 ');
  return t.split("\n").map(line=>line.trimEnd()).join("\n");}
 let lastNs='';for(const d of all.values()){if(!retained.has(d.key))continue;const ctx=d.ctx.split('\n').filter(l=>l.startsWith('open ')).map(l=>l.split(/\s+/).filter(n=>!/^H[12]|^W844/.test(n)||names.has(n)).join(' ')).filter(l=>l!=='open').join('\n');const sig=d.ns+'|'+ctx;if(sig!==last){if(last)parts.push('end '+lastNs+'\nend\n');parts.push('section\n'+(ctx?ctx+'\n':'')+'namespace '+d.ns+'\n');last=sig;lastNs=d.ns;}parts.push(convert(d)+'\n');names.add(d.ns);}
 if(last)parts.push('end '+lastNs+'\nend\n');
 const imports=sources[2].split('\n').filter(l=>l.startsWith('import ')).join('\n').replace('R2_H4_R1_H1_R1_H4_R1','R2_H4_R1_H1_R1');
 const hdr=`-- Credit: @tharunekam constructed the five absolute prime-count certificates.
-- Prior Lean work: @tushargupta-hy developed the segmented sieve and the
-- modular certificates in #167887, #168753 and #188865. @VestigeClub
-- formalized the reduction to the endpoint bounds in #19510 and #25375.

/-!
Five absolute prime-count bounds at the indices of Khai-Hoan Nguyen-Dang's
counterexample. The segmented sieve and special-leaf identities adapt
@tushargupta-hy's kernel certificates in upstream PRs #167887, #168753
and #188865. This proof recomputes the absolute quotient and special-leaf
states and bounds each prime count to recover its unique representative.
-/`;
 const conj=`theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4
  rw [W844T4.endpoint, W844T5.endpoint, W844T6.endpoint, W844Large3.endpoint, W844Large4.endpoint]
  decide
`;
 return {text:imports+'\n\n'+hdr+'\n\n'+parts.join('')+'\n'+conj,used:[...retained.keys()],all:all.size};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const id='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4';
  const inputs=[4,3,1,2].map(n=>fs.readFileSync(new URL('../proofs/'+id+'.R1.H'+n+'.lean',import.meta.url),'utf8'));
  const result=direct(inputs,decls);
  if(Buffer.byteLength(result.text)>512*1024)throw Error('direct source exceeds checker limit');
  fs.writeFileSync(new URL('proofs/'+id+'.lean',import.meta.url),result.text);
}
