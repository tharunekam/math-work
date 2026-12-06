'use strict';
function verify(rec) {
  function g(a,b) {return b===0n?(a<0n?-a:a):g(b,a%b);}
  function power(a,e,n) {
    a=(a%n+n)%n;
    let z=1n;for(const c of e.toString(2)){z=z*z%n;if(c==='1')z=z*a%n;}
    return z;
  }
  const done=new Set();
  function prime(p) {
    if(done.has(p))return;
    if(p===2n){done.add(p);return;}
    if(p<=2n||p%2n===0n)throw Error('invalid prime candidate');
    const c=rec.memo[p];if(!c)throw Error('missing Lucas certificate');
    const a=BigInt(c.a),qs=c.factors.map(BigInt);
    if(qs.reduce((u,v)=>u*v,1n)!==p-1n||power(a,p-1n,p)!==1n)throw Error('Fermat/Lucas');
    for(const q of new Set(qs)){
      prime(q);if(g(power(a,(p-1n)/q,p)-1n,p)!==1n)throw Error('Lucas gcd');
    }
    done.add(p);
  }
  const m=BigInt(rec.m),M=3n*2n**(m+2n),order=2n**m,seen=new Set(),classes={};
  if(M!==BigInt(rec.M))throw Error('modulus');
  for(const row of rec.rows) {
    const a=BigInt(row.a),b=BigInt(row.b),cls=BigInt(row.cls);
    if((a-b*cls)%M!==0n || (a*b)%2n===0n || g(b,6n)!==1n ||g(a,b)!==1n||seen.has(cls))throw Error('representative');
    seen.add(cls);
    let n=1n,E=0n;
    const lp=new Set();
    for(const v of row.local) {
      const p=BigInt(v.p),j=BigInt(v.e),d=BigInt(v.v);
      if(d<1n||lp.has(p)||j<0n||j>=order||(p-1n)%order!==0n)throw Error('local input');
      lp.add(p);prime(p);
      const z=power(a*power(b,p-2n,p),1n,p);
      if(power(z,order/2n,p)!==p-1n||power(z,j,p)!==power(3n,(p-1n)/order,p))throw Error('local octic root');
      n*=p**d;E=(E+d*j)%order;
    }
    if(2n*n!==a**(order/2n)+b**(order/2n)||n!==BigInt(row.n)||E!==BigInt(row.E))throw Error('norm or character');
    const q=Number(cls%24n);if(classes[q]!==undefined&&classes[q]!==Number(E))throw Error('class table');
    classes[q]=Number(E);
  }
  for(let i=1n;i<M;i+=2n)if(i%3n!==0n&&!seen.has(i))throw Error('missing residue '+i);
  return {m:rec.m,modulus:Number(M),residues:seen.size,certifiedPrimes:done.size,classes};
}
if(require.main===module) {
  const fs=require('fs');
  for(const path of process.argv.slice(2))console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(path,'utf8')))));
}
