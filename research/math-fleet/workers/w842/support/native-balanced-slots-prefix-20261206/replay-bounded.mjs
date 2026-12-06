import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {performance} from 'node:perf_hooks';
const source=readFileSync(new URL('./balanced-slots-512.mjs',import.meta.url));
const hash=createHash('sha1').update(`blob ${source.length}\0`).update(source).digest('hex');
assert.equal(hash,'f526f37ba8d95aebf36e93d655fdc78100956fad');
// Append exports only; CLI guard is false for this data-URL import.
const mod=await import('data:text/javascript;base64,'+Buffer.concat([source,Buffer.from('\nexport {finiteBound,mixedRecurrence,convolvedRecurrence,verifyTail};\n')]).toString('base64'));
mod.verifyTail();
let max=0,first=0;const sums=Array(10).fill(0), rows=[];
const start=performance.now();
for(let S=58;S<=1024;S++){
  const x=mod.finiteBound(S,mod.mixedRecurrence),y=mod.finiteBound(S,mod.convolvedRecurrence);
  assert.equal(x,y,`S=${S}`);
  sums[S%10]+=x; if(x>max){max=x;first=S;} rows.push([S,x]);
}
console.log(JSON.stringify({sourceBlob:hash,sourceSHA256:createHash('sha256').update(source).digest('hex'),node:process.version,range:[58,1024],cases:rows.length,recurrenceChecks:2*rows.length,maximumMillionths:max,firstMaximum:first,sumsByResidue:sums,rowsSHA256:createHash('sha256').update(JSON.stringify(rows)+'\n').digest('hex'),elapsedSeconds:(performance.now()-start)/1000},null,2));
