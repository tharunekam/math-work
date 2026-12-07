import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const rows=JSON.parse(readFileSync(new URL('./square-examples.json',import.meta.url)));
let nextZ=3n,nextS=2n;
for (const row of rows) {
  const z=BigInt(row.z),s=BigInt(row.s),L=s*s;
  assert.equal(z*z-2n*L,1n);
  assert.equal((3n*L+1n)%16n,13n);
  // k=K/s. The discriminant of c-2, divided by k², is 4(3s²+1)/s².
  const K=2n*(z+s);
  assert.equal(K*K-4n*K*s+8n*L,4n*(3n*L+1n));
  assert.equal(K*K-4n*K*s-4n*L,4n);
  // The critical value k-k²/4 equals -1-1/L.
  assert.equal(4n*K*s-K*K,-4n*(L+1n));
  assert.equal(z,nextZ);
  assert.equal(s,nextS);
  [nextZ,nextS]=[17n*z+24n*s,12n*z+17n*s];
  let v=z,w=z+2n*s;
  for(let i=0;i<=row.i;i++) {
    assert.equal((z-s)*w*w-(z+s)*v*v,2n*s);
    const M=(z+s)*v*v+s;
    assert.equal(M,(z-s)*w*w-s);
    const accepted=(M*M-1n)%(2n*L)===0n;
    assert.equal(accepted,(2n*BigInt(i)+1n)%(s/2n)===0n);
    if(i<row.i) [v,w]=[z*z*v+2n*s*(z-s)*w,2n*s*(z+s)*v+z*z*w];
  }
  assert.equal(v,BigInt(row.v));
  assert.equal(w,BigInt(row.w));
  const M=(z+s)*v*v+s,c=(M*M-1n)/L-1n;
  assert.equal(c,BigInt(row.c));
  const h=(v*v-1n)/2n,H=(w*w-1n)/2n,xs=[L,h,H,(c-3n)/2n];
  assert.deepEqual(xs.map(String),row.x);
  const y=xs.map((x,i)=>{
    const value=BigInt(row.y[i]);
    assert(value>0n);
    assert.equal(value*value,(1n+x)*(1n+2n*x)*(1n+c*x));
    return value;
  });
  assert.equal(y[0],(L+1n)*z*v*w);
  console.log('Verified prescribed square',String(L),'with',String(c).length,'coefficient digits.');
}
