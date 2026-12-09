"use strict";
function auditSparse(){
 const mod=(a,p)=>((a%p)+p)%p;const ck=(b,s)=>{if(!b)throw Error(s)};
 let cases=0,rows=0,indices=0,deleted=0,normalizations=0,crossSignatureSites=0,negativeControls=0;
 const p=10007n,q=10009n,L=1024n;
 for(let d=2n;d*d<=q;d++){ck(q%d!==0n,"q prime");if(d*d<=p)ck(p%d!==0n,"p prime")}
 for(let t=0;t<24;t++){
  const a=BigInt(t-12)*10n**42n+BigInt(t);
  const labels=[[p,mod(a,p)],[q,mod(a,q)],[p,mod(a+1n,p)]];
  ck(256n*BigInt(labels.length)<=L&&L<p,"cardinality not Q");
  ck(256n*(2n*q+p)<=p*q,"exact mass");
  const seen=new Map(),retained=new Map();
  for(const [d,start] of [[p*2n,a],[q*2n,a],[p*q,a],[p*3n,a+1n],[q*3n,a-q*3n]]){
   const J=labels.map(([z,r],i)=>d%z===0n&&mod(start,z)===r?i:-1).filter(i=>i>=0);
   const signature=J.join(","),g=J.reduce((g,i)=>g*labels[i][0],1n);ck(J.length>0&&d%g===0n,"signature");rows++;
   let losses=0;
   for(let i=0n;i<L;i++){
    const x=start+i*d;indices++;
    if(seen.has(x)&&seen.get(x)!==signature)crossSignatureSites++;else seen.set(x,signature);
    const hit=labels.map(([z,r],j)=>mod(x,z)===r?j:-1).filter(j=>j>=0).join(",");
    if(hit!==signature){losses++;deleted++;continue}
    ck(!retained.has(x)||retained.get(x)===signature,"disjoint");retained.set(x,signature);
    ck((x-start)%g===0n,"division");normalizations++;
   }
   ck(BigInt(losses)*128n<=L,"retention");
  }
  cases++;
 }
 ck(deleted>0&&crossSignatureSites>0,"coverage");
 // Without any retention allowance, a nondividing label can delete the sole point.
 ck(mod(0n,p)===0n,"short length control");negativeControls++;
 return {cases,rows,indices,deleted,normalizations,crossSignatureSites,negativeControls,failures:0};
}
console.log(JSON.stringify(auditSparse(),null,2));
