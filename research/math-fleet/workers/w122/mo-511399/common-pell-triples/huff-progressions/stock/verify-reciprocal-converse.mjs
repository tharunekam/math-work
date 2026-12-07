import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const gcd=(x,y)=>y?gcd(y,x%y):x;
function primitiveRows(abc,marks) {
  const [a,b,c]=abc.map(BigInt),d=b-a,e=c-b;
  const inputs=[[0n,1n],...marks.map(row=>row.map(BigInt))];
  const T=inputs.reduce((n,[,y])=>n/gcd(n,y)*y,1n);
  const raw=inputs.map(([x,y])=>{
    const A=1n+a*x,B=1n+b*x,C=1n+c*x,m=T/y;
    assert(y*y===A*B*C && m*y===T);
    return [c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].map(v=>v*m);
  });
  const g=raw.flat().reduce(gcd),rows=raw.map(row=>row.map(v=>v/g));
  assert.equal(rows.flat().reduce(gcd),1n);
  const [k0,l0,n0,w0,s0]=rows[0],K=k0*l0,V=n0*w0,S=a*l0*(k0+w0),D=k0-n0;
  const lcm=(x,y)=>x/gcd(x,y)*y;
  const J=d*e*(c-a);
  const intrinsic=inputs.reduce((M,[x,y])=>{
    const A=1n+a*x,B=1n+b*x,C=1n+c*x;
    const common=[c*d*e*A,a*c*d*B*C,a*d*e*C,a*c*e*A*B,a*b*d*C*C].reduce(gcd);
    assert.equal(J%common,0n);
    return lcm(M,y*(J/common));
  },1n);
  assert.equal(intrinsic,D);
  assert.equal(D*D*a*c*c,K*(c-a)**2n*e);
  assert.equal(D*D*a*a*c,V*(c-a)**2n*d);
  assert(D%T===0n && (J*T)%D===0n);
  assert.equal(b*l0*w0,S);assert.equal(c*w0*s0,S);
  for (const [i,[k,l,n,w,s]] of rows.entries()) {
    const x=inputs[i][0];
    assert.equal((k-n)*inputs[i][1],D);
    assert(k*l===K && n*w===V && n+s===l && k*w*s===n*l*(k+w));
    assert.equal(l*(k+w),l0*(k0+w0)+S*x);
    assert.equal(l*w,l0*w0+S*x);
    assert.equal(w*s,w0*s0+S*x);
    assert.equal(K*V*(l*(k+w))*(l*w)*(w*s),(l*l*n*w*(k+w))**2n);
  }
  return {abc,inputCount:marks.length,K:String(K),V:String(V),S:String(S),D:String(D),rows:rows.map(r=>r.map(String))};
}

const controls=JSON.parse(readFileSync(new URL('./reciprocal-converse-controls.json',import.meta.url),'utf8'));
for (const {abc,marks,primitive} of controls) assert.deepEqual(primitiveRows(abc,marks),primitive);
console.log(JSON.stringify({models:controls.length,positiveMarks:controls.reduce((s,c)=>s+c.marks.length,0),totalRows:controls.reduce((s,c)=>s+1+c.marks.length,0)}));
