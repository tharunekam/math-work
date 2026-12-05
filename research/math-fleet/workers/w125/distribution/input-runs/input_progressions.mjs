import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const expected=JSON.parse(readFileSync(new URL('input_progressions.json',import.meta.url)));
const T=n=>n*(n+1)/2;
const digitDiff=w=>[...w].slice(1).reduce((v,d,i)=>10*v+Math.abs(Number(d)-Number(w[i])),0);
for(const [i,entry] of expected.entries()){
  const k=i+1,q=10**(k+1),p=5**k,M=2*q;
  const squares=new Set(Array.from({length:p},(_,i)=>i*i%p));
  const states=Array.from({length:M},(_,n)=>{
    const tail=String(T(n)%q).padStart(k+1,'0');
    const b=squares.has((8*digitDiff(tail)+1)%p);
    if(T(n)>=10**k || b) return b;
    return Number.isInteger(Math.sqrt(8*digitDiff(String(T(n)))+1));
  });
  assert.equal(states.filter(Boolean).length,entry.accepted_classes);
  for(const length of [8,9,10]){
    const residues=new Set();
    for(let a=0;a<M;a++){
      if(Array.from({length},(_,s)=>states[(a+s)%M]).every(Boolean)) residues.add(a%200);
    }
    assert.deepEqual([...residues].sort((a,b)=>a-b),entry.start_classes_modulo_200[length]);
  }
  let best=0;
  for(let d=1;d<M;d+=2){
    if(d%5===0) continue;
    // Begin each run just after a rejection and inspect only that run.
    let longest=0;
    for(let n=0;n<M;n++){
      if(states[n] || !states[(n+d)%M]) continue;
      let run=0,r=(n+d)%M;
      while(states[r]) {run++;r=(r+d)%M;}
      longest=Math.max(longest,run);
    }
    if(d===1) assert.equal(longest,entry.maximum_ordinary_run);
    best=Math.max(best,longest);
  }
  assert.equal(best,entry.maximum_unit_stride_run);
}
console.log('All 200 and 2000 periodic residue classes and every unit-stride run match.');
