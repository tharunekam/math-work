'use strict';
function modpow(a,e,n) {
  let v=1n;
  while(e>0n) {
    if(e%2n) v=v*a%n;
    a=a*a%n;
    e/=2n;
  }
  return v;
}
function pointSymbol(k0) {
  const k=BigInt(k0);let n=(k**4n+1n)/2n;
  let eTotal=0;
  const factors=[];
  function accumulate(p,v) {
    if(p%8n!==1n || modpow(k,4n,p)!==p-1n) throw Error('residue degree');
    const target=modpow(3n,(p-1n)/8n,p);let e=0;
    while(e<8&&modpow(k,BigInt(e),p)!==target)++e;
    if(e===8)throw Error('primitive root');
    eTotal=(eTotal+e*v)%8;factors.push({p:p.toString(),v,e});
  }
  for(let p=3n;p*p<=n;p+=2n){let v=0;while(n%p===0n){++v;n/=p;}if(v)accumulate(p,v);}
  if(n>1n)accumulate(n,1);
  return {k:k0,oct:eTotal,factors};
}
function run() {
  const rows=[],by24={};
  for(let k=1;k<384;k+=2) {
    const row=pointSymbol(k),cls=k%24;
    if(row.factors.reduce((v,f)=>v*BigInt(f.p)**BigInt(f.v),1n)!==(BigInt(k)**4n+1n)/2n)throw Error('factorization');
    if(by24[cls]!==undefined && by24[cls]!==row.oct)throw Error('class table');
    by24[cls]=row.oct;rows.push(row);
  }
  return {modulus:384,number:rows.length,by24,rows};
}
if(require.main===module) console.log(JSON.stringify(run(),null,2));
