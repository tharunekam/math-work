// Inspect the two even records inside the independently reproduced 70-column screen.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function evenRecords(rows){const settings=[[64,2**26],[66,2**27]],out=[];for(const [e,P] of settings){ const i=e/2, S=rows.filter(([m,w])=>m<P&&(w===null||w>=i)).map(([m])=>m);const lookup=new Map();for(const m of S)lookup.set((m+i)%P,m);const histogram=[0,0];let parity=0,q0=1,q1=0,q2=0;for(let t=0;t<P;t++){if(lookup.has(t))histogram[parity]++;const j=e-1,word=j<64?q1:q2;parity^=1^((word>>>(j%32))&1);q2^=(q2<<1)|(q1>>>31)|(q2<<2)|(q1>>>30);q1^=(q1<<1)|(q0>>>31)|(q1<<2)|(q0>>>30);q0^=(q0<<1)|(q0<<2);}const delta=(q2>>>((e+1)%32))&1;const actual=rows.filter(([m,w])=>m<2*P&&(w===null||w>i)).length;out.push({e,P,old:S.length,rankParity:histogram,fullWhiteParity:parity,delta0:delta,forcedLost:histogram[1-delta],atMost:2*S.length-histogram[1-delta],actual})}return out}
const receipt=JSON.parse(readFileSync(new URL('./long-screen.json',import.meta.url),'utf8'));
const result=evenRecords(receipt.spatial.rows);
assert.deepEqual(result.map(r=>[r.rankParity,r.forcedLost,r.actual]),[[[5,3],3,13],[[7,6],6,14]]);
console.log(JSON.stringify(result,null,2));
