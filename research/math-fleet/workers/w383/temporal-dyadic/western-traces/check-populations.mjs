import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const cert=JSON.parse(readFileSync(new URL("population-certificate.json",import.meta.url)));
const tick=(l,b,r)=>l^(b|r);
for (const item of cert.bounds) {
  const P=(l,b,r)=>item.potential[l+2*b+4*r];
  assert.equal(Math.max(...item.potential)-Math.min(...item.potential),item.constant);
  for (let word=0; word<32; word++) {
    const [w,l,b,r,e]=[0,1,2,3,4].map(k=>(word>>k)&1);
    const next=tick(l,b,r), rise=(1-b)*next;
    const gain={west_white:(1-w)-item.factor*(1-b),
      west_black:w-item.factor*b,excess_center_black_per_rise:b-w-item.factor*rise,
      excess_west_black_per_rise:w-b-item.factor*rise}[item.name];
    assert(gain+P(l,b,r)<=P(tick(w,l,b),next,tick(b,r,e)));
  }
}
for(const torus of cert.tori){
  let c=torus.center,e=torus.east;
  const columns=[];
  for(let j=0;j<torus.space;j++){
    columns.push(c);
    const rot=(c>>>1)|((c&1)<<(torus.time-1));
    [c,e]=[rot^(c|e),c];
  }
  assert.deepEqual([c,e],[torus.center,torus.east]);
  const at=(j,t)=>(columns[((j%torus.space)+torus.space)%torus.space]>>(t%torus.time))&1;
  let center=0,west=0,rises=0;
  for(let t=0;t<torus.time;t++){
    for(let j=0;j<torus.space;j++) assert.equal(at(j,t+1),tick(at(j+1,t),at(j,t),at(j-1,t)));
    center+=at(0,t);west+=at(2,t);rises+=(1-at(0,t))*at(0,t+1);
  }
  assert.deepEqual([center,west,rises],[torus.center_black,torus.west_black,torus.rises]);
}
let row=1n;
const samples=[];
for(let t=0;t<=80;t++){
  const at=z=>t+z<0?0:Number((row>>BigInt(t+z))&1n);
  samples.push([at(0),at(-2)]);
  row=(row<<2n)^(row|(row<<1n));
}
for(const sample of cert.singleton){
  let center=0,west=0,rises=0;
  for(let t=sample.a;t<sample.a+sample.n;t++){
    center+=samples[t][0];west+=samples[t][1];rises+=(1-samples[t][0])*samples[t+1][0];
  }
  assert.deepEqual([center,west],[sample.black,sample.west_black]);
  if(sample.rises!==undefined)assert.equal(rises,sample.rises);
}
console.log("All four potential inequalities, two complete periodic orbits, and three genuine singleton windows passed.");
