import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {performance} from 'node:perf_hooks';
const source=readFileSync(new URL('./balanced-slots-512.mjs',import.meta.url));
const hash=createHash('sha1').update(`blob ${source.length}\0`).update(source).digest('hex');
assert.equal(hash,'f526f37ba8d95aebf36e93d655fdc78100956fad');
const mod=await import('data:text/javascript;base64,'+Buffer.concat([source,Buffer.from('\nexport {finiteBound,mixedRecurrence,convolvedRecurrence,verifyTail};\n')]).toString('base64'));
mod.verifyTail();
const start=performance.now(), digest=createHash('sha256');
let maximum=0,first=0;const sums=Array(10).fill(0),rows=[];
for(let S=1025;S<=1280;S++){
  const bound=mod.finiteBound(S,(...args)=>{
    const a=mod.mixedRecurrence(...args),b=mod.convolvedRecurrence(...args);
    assert.equal(a,b,`raw coefficient S=${S}`);
    digest.update(`${S}:${a}\n`);
    return a;
  });
  if(bound>maximum){maximum=bound;first=S;}
  sums[S%10]+=bound; rows.push([S,bound]);
}
console.log(JSON.stringify({sourceBlob:hash,sourceSHA256:createHash('sha256').update(source).digest('hex'),node:process.version,range:[1025,1280],cases:rows.length,recurrenceChecks:2*rows.length,rawCoefficientEqualities:rows.length,maximumMillionths:maximum,firstMaximum:first,sumsByResidue:sums,rowsSHA256:createHash('sha256').update(JSON.stringify(rows)+'\n').digest('hex'),rawCoefficientsSHA256:digest.digest('hex'),elapsedSeconds:(performance.now()-start)/1000},null,2));
