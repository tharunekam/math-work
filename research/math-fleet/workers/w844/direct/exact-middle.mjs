// Generate the alternative direct proof when its independent exact-middle kernel
// route is needed. Write to stdout so the ordinary checked source is preserved.
// Run: node exact-middle.mjs > /path/to/alternative.lean
import fs from 'node:fs';
import {decls,direct} from './assemble.mjs';

function exactAlternative(source,generic,benchmark) {
  const k=source.indexOf('end H1P2E\nend\n')+'end H1P2E\nend\n'.length;
  if(k<'end H1P2E\nend\n'.length)throw Error('missing exact popcount helper');
  let result=source.slice(0,k)+'\n'+generic+'\n'+source.slice(k);
  const B=70368744177663,toSigned=n=>n>B/2?n-B:n,lit=n=>n<0?'('+n+')':String(n);
  const tmpl=benchmark.slice(benchmark.indexOf('noncomputable def blockL'),benchmark.indexOf('theorem at20480'));
  const pattern=/namespace (W844(?:Large[34]|T[456]))\n(def PLm : ℕ :=[\s\S]*?)noncomputable def blockValueL([\s\S]*?)(?=end \1\n)/g;
  result=result.replace(pattern,(whole,ns,masks,tail)=>{
    const [_,x,y,re,sl]=tail.match(/:= state (\d+) (\d+) (\d+) (\d+) a/);
    const name=tail.match(/theorem middle : ([\w.]+) /)[1];
    const sorted=tail.match(/\(by decide\) \(by decide\) (sorted\d*) \(by decide\) \(by decide\) hc/)[1];
    let v=tmpl.replace(/\b(28006150079|3036|410|54)\b/g,n=>({'28006150079':x,'3036':y,'410':re,'54':sl})[n]).replace(' sorted (by decide) hS',' '+sorted+' (by decide) hS').replace('theorem advance (A S n : ℕ) (before delta after : ℤ)','theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ)');
    const rows=[...tail.matchAll(/def m(\d+) : QM \d+ (\d+) := advM (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) m\d+/g)];
    if(!rows.length)throw Error('missing middle rows');
    let last=0,end=0;for(const [,j,d,a,S,W,n,b,c] of rows){const before=toSigned(+b),after=toSigned(+d),delta=after-before;
      if((delta%B+B)%B!==+c)throw Error('bad arithmetic residue');
      const stride=+S>524286?+S/2:+S, count=+S>524286?2*(+n):+n;
      v+=`theorem m${j} : At ${j} ${lit(after)} := midAdvance ${stride} ${count} ${lit(delta)} ${+a===0?'beginState':'m'+a}\n`;last=+j;end=after;}
    v+=`theorem exactMiddle : ${name} ${x} ${y} ${re} = (${end} : ℤ) := by
  have h := finish (x := ${x}) (y := ${y}) (Re := ${re}) (s := ${sl}) (d := 15) (A := ${last}) (M := 0)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  have h' : ${name} ${x} ${y} ${re} = state ${x} ${y} ${re} ${sl} ${last} := by
    simpa only [Int.ModEq, Int.emod_zero] using h
  exact h'.trans m${last}

theorem middle : ${name} ${x} ${y} ${re} % ${B} = ${(end%B+B)%B} := by
  rw [exactMiddle]
  decide
`;
    return 'namespace '+ns+'\n'+masks+v;
  });return result;
}

const id='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4';
const generic=fs.readFileSync(new URL('../ranks/MiddleExact.lean',import.meta.url),'utf8');
const benchmark=fs.readFileSync(new URL('../ranks/MiddleBenchmark.lean',import.meta.url),'utf8');
const inputs=[4,3,1,2].map(n=>fs.readFileSync(new URL('../proofs/'+id+'.R1.H'+n+'.lean',import.meta.url),'utf8'));
const result=direct(inputs.map(source=>exactAlternative(source,generic,benchmark)),decls);
if(Buffer.byteLength(result.text)>512*1024)throw Error('direct source exceeds checker limit');
process.stdout.write(result.text);
