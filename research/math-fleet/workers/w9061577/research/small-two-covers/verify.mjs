import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {verifyCovariants} from '../fixed-sum-descent/covariants.mjs';
const forms=JSON.parse(readFileSync(new URL('./forms.json',import.meta.url),'utf8'));
const directory=new URL('../../verification/signed-pairs-65-256/selmer-and-good/covers/',import.meta.url);
const origin=new Map();
function parse(text) {
  const out=Array(5).fill(0n);
  for(const term of text.replaceAll(' ','').replaceAll('-','+-').split('+').filter(Boolean)){
    const m=term.match(/^(-?[0-9]*)(?:\*?x(?:\^([0-4]))?)?$/);
    if(!m)throw Error('unrecognized polynomial term '+term);
    const degree=term.includes('x')?Number(m[2]??1):0;
    out[4-degree]+=m[1]==='-'?-1n:m[1]===''?1n:BigInt(m[1]);
  }
  return out;
}
const eval4=(f,s,t)=>f.reduce((a,v,i)=>a+BigInt(v)*s**BigInt(4-i)*t**BigInt(i),0n);
for(const file of readdirSync(directory).filter(x=>x.endsWith('.log'))){
  for(const line of readFileSync(new URL(file,directory),'utf8').split('\n')){
    const m=line.match(/^\["form", (-?\d+), (\d+), (.*?), \[/);
    if(m)origin.set(m[1]+'/'+m[2],parse(m[3]));
  }
}
assert.equal(origin.size,113);
for(const r of forms){
  const key=r.j+'/'+r.id,original=origin.get(key);
  assert(original);origin.delete(key);
  const [a,b,c,d]=r.M.map(BigInt),z=BigInt(r.scale),o=verifyCovariants(8782,r.j,original);
  const v=verifyCovariants(8782,r.j,r.F);assert.deepEqual(v.G,r.G);assert.equal(v.B,r.B);
  assert(a*d!==b*c && z!==0n);
  // Agreement at five integer arguments proves both quartic identities.
  for(let t=-2n;t<=2n;t++){
    const s0=a*t+b,t0=c*t+d;
    assert.equal(eval4(original,s0,t0),z*z*eval4(r.F,t,1n));
    assert.equal(eval4(o.G,s0,t0)*BigInt(r.B),z*z*BigInt(o.B)*eval4(r.G,t,1n));
  }
}
assert.equal(origin.size,0);
console.log('Verified all 113 rationally invertible covering transformations against native PARI logs.');
