'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const L=Number(process.argv[2]),o=require('./options.json')[L];assert(o);
const S=require('./port/run').original(),P=S.ingredients(L,{grids:o.grids,local:o.local,taylor:o.local}),M=S.model(L,P),z=require('./port/corrected/input/run').inputs(),g=require('./port/corrected/graph').instantiate(z.b,z.raw,JSON.parse(JSON.stringify(z.p)),L),scalar=g.scalar(),vmin=Math.min(...scalar.local.failures.map(x=>x.rawMinimum));
assert.equal(vmin,o.primitive);const raw=M.entries.map(e=>S.record(M,e.row));let at=0;for(const v of raw){assert.equal(v[0],at);at=v[1];assert.equal(v[4],BigInt(v[2])*100000n>1193503045604n);}assert.equal(at,711643);
const result={n:46,L,primitive:vmin,goal:'1193503045604',domain:[0,at],rows:raw,open:raw.filter(x=>!x[4]&&x[1]>vmin).map(x=>[Math.max(vmin,x[0]),x[1]])};
if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify({result,parts:P}));console.log(JSON.stringify(result));
