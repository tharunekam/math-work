import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const original = readFileSync(new URL('./balanced-slots-512.mjs',import.meta.url),'utf8');
assert.equal(createHash('sha256').update(original).digest('hex'),'77c8caf5bdcc1a2239e1b8a71c190ae9b7b9011b1b67510f698d96bd5153a176');
const {finiteBound,mixedRecurrence,convolvedRecurrence,verifyTail} = await import('data:text/javascript;base64,'+Buffer.from(original+'\nexport {finiteBound,mixedRecurrence,convolvedRecurrence,verifyTail};\n').toString('base64'));
verifyTail();
const digest=createHash('sha256');
let max=0,firstMax=0,sum=0;
for(let S=1537;S<=1792;S++) {
  const value=finiteBound(S,(...args)=>{
    const a=mixedRecurrence(...args), b=convolvedRecurrence(...args);
    assert.equal(a,b,`coefficient at ${S}`);
    digest.update(`${S}:${a}\n`);
    return a;
  });
  sum+=value;
  if(value>max){max=value;firstMax=S;}
}
console.log(JSON.stringify({firstS:1537,lastS:1792,cases:256,recurrenceEvaluations:512,coefficientDisagreements:0,maximumMillionths:max,firstMaximum:firstMax,sumMillionths:sum,coefficientSHA256:digest.digest('hex'),tailAssertions:'passed'},null,2));
