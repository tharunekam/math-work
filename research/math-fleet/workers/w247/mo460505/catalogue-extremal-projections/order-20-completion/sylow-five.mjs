import assert from 'node:assert/strict';
const profiles=[];
for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)for(let c=0;c<=3;c++)for(let d=0;d<=3;d++){
 const r=[a,b,c,d]; if(r.reduce((s,x)=>s+x*(x-1)/2,0)===4)profiles.push(r);
}
const max=Math.max(...profiles.flatMap(x=>profiles.map(y=>x.reduce((s,z,i)=>s+z*y[i],0))));
assert.equal(max,16);assert(max<25);
console.log(JSON.stringify({columnProfiles:profiles.length,maxDotProduct:max,required:25}));
