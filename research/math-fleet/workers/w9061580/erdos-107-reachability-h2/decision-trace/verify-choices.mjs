import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encode16,admissible} from '../formula.mjs';
import {verifyRUP} from '../check-rup.mjs';
import {replayChoices} from './replay-choices.mjs';
function readChoices(bytes, lengths){
  const total=lengths.reduce((a,b)=>a+b,0);
  if(bytes.length!==Math.ceil(12*total/8))throw Error('Invalid branch record length');
  let bit=0;
  const result=[];
  for(const n of lengths){
    const row=[];
    for(let i=0;i<n;i++){
      const at=bit>>3, shift=bit&7;
      const x=((bytes[at]|((bytes[at+1]??0)<<8))>>shift)&4095;
      const variable=x>>1;
      if(variable<1||variable>1925)throw Error('Invalid branch variable');
      row.push(x&1?-variable:variable);
      bit+=12;
    }
    result.push(row);
  }
  if((bit&7) && (bytes[bytes.length-1]>>(bit&7)))throw Error('Nonzero padding');
  return result;
}
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const manifest=JSON.parse(read('manifest.json')),expected=JSON.parse(read('../case-receipts.json'));
const C=encode16(),words=admissible(),bits=Array.from({length:14},(_,i)=>C.ids.get('o'+[i,i+1,i+2].join(',')));
let cases=0, decisions=0, conflicts=0, recheckedPropagations=0;
for(const part of manifest.parts){
  assert.equal(part.from,cases);
  const packed=Buffer.from(read(part.name).trim(),'base64');
  assert.equal(packed.length,part.bytes);
  const choices=readChoices(packed,part.lengths);
  for(const row of choices){
    const [j,w,cf,d,lits,prop]=expected[cases];
    assert.equal(j,cases);
    assert.equal(words[cases],w);
    const units=bits.map((v,i)=>w>>i&1?v:-v);
    let at=0;
    const result=replayChoices(C.vars,C.clauses,units,()=>row[at++]);
    assert.equal(result.unsat,true);
    assert.equal(result.conflicts,cf);
    assert.equal(at,row.length);
    assert.equal(at,d);
    assert.equal(result.proof.reduce((n,c)=>n+c.length,0),lits);
    const checked=verifyRUP(C.vars,C.clauses,units,result.proof);
    assert.equal(checked,prop);
    cases++;decisions+=at;conflicts+=cf;recheckedPropagations+=checked;
  }
}
const totals={cases,decisions,conflicts,recheckedPropagations};
assert.deepEqual(totals,manifest.summary);
console.log(JSON.stringify(totals));
