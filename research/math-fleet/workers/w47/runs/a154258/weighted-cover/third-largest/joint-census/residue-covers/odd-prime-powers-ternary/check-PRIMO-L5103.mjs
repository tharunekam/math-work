import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {verifyEllipticRows} from './AtkinMorain.mjs';
import {periodDivisor} from './powers-arithmetic.mjs';

function verifyPrimoCertificate(record){
  const mod=(x,n)=>(x%n+n)%n;
  function gcd(a,b){
    while(b)[a,b]=[b,a%b];
    return a<0n?-a:a;
  }
  function inverse(x,n){
    let a=x,b=n,u=1n,v=0n;
    while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}
    assert.equal(a,1n);return mod(u,n);
  }
  function exp(x,e,n){
    let y=1n;
    while(e){if(e&1n)y=y*x%n;x=x*x%n;e>>=1n;}
    return y;
  }
  function quadraticPower(z,e,P,Q,n){
    function mult(x,y){
      const c=x[1]*y[1];
      return [mod(x[0]*y[0]-Q*c,n),mod(x[0]*y[1]+x[1]*y[0]+P*c,n)];
    }
    let y=[1n,0n];
    while(e){if(e&1n)y=mult(y,z);z=mult(z,z);e>>=1n;}
    return y;
  }
  let n=BigInt(record.n);
  const counts=[0,0,0,0,0];
  for(const [index,row] of record.chain.entries()){
    const kind=row.type;
    assert(Number.isInteger(kind)&&kind>=0&&kind<=4);
    counts[kind]++;
    if(kind===0){
      assert.equal(index,record.chain.length-1);
      assert(n>=2n&&n<1000000000n);
      for(let d=2n;d*d<=n;d++)assert(n%d!==0n);
      continue;
    }
    assert.equal(n%2n,1n);
    const s=BigInt(row.S),q=BigInt(row.R);
    assert(s>0n&&q>2n&&q<n);
    if(kind===1){
      const b=BigInt(row.B);
      assert.equal(s*q,n-1n);assert(q*q>n);
      assert.equal(exp(b,n-1n,n),1n);
      assert.equal(gcd(exp(b,s,n)-1n,n),1n);
    }else if(kind===2){
      const Q=BigInt(row.Q),P=mod(Q,2n)+1n;
      assert.equal(s*q,n+1n);assert((q-1n)**2n>n);
      assert.equal(gcd(2n*Q*(P*P-4n*Q),n),1n);
      const z=[n-1n,mod(P*inverse(Q,n),n)];
      assert.deepEqual(quadraticPower(z,n+1n,P,Q,n),[1n,0n]);
      const [a,b]=quadraticPower(z,s,P,Q,n);
      assert.equal(gcd(gcd(a-1n,b),n),1n);
    }else{
      let a,b;
      if(kind===3){a=BigInt(row.A);b=BigInt(row.B);}
      else{
        const j=mod(BigInt(row.J),n),k=mod(1728n-j,n);
        a=mod(3n*j*k,n);b=mod(2n*j*k*k,n);
      }
      const x=mod(BigInt(row.T),n),l=mod(x*x*x+a*x+b,n);
      const curveA=mod(a*l*l,n),X=mod(x*l,n),Y=mod(l*l,n),trace=n+1n-s*q;
      assert.equal(verifyEllipticRows(n,[[n,trace,s,curveA,[X,Y]]]),q);
    }
    n=q;
  }
  assert.equal(counts[0],1);
  return {counts,terminal:String(n)};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const record=read('L5103-PRIMO3.json');
const root=BigInt(record.n);
const target=read('seven-progression-products-22.json').find(row=>row.T===10206);
assert.equal(target.cofactor,record.n);
assert.equal(periodDivisor(10206)%root,0n);
for(const q of [2,3,7])assert.notEqual(periodDivisor(10206/q)%root,0n);
const verdict=verifyPrimoCertificate(record);
assert.deepEqual(verdict,{counts:[1,6,5,23,60],terminal:'326384677'});
console.log('PRIMO chain verified with exact root and exact Fibonacci pair period 10206',JSON.stringify(verdict));
export {verifyPrimoCertificate};
