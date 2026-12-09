// Independent exact arithmetic verifier for bands 11,12,14.
// All numbers used here are safe integers (products < 10^10).
const M=443520, cap=100000;
const pow=(a,n,p)=>{let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z};
const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
const ord=(a,p)=>{let z=a%p,o=1;while(z!==1){z=z*a%p;o++;if(o>=p)throw Error('bad order')}return o};
const ps=[];
for(let p=3;p<cap;p+=2)if(prime(p)&&pow(4,M,p)===1){
  const o=ord(4,p);if(M%o)throw Error('period');
  const sq=new Uint8Array(p),z=new Uint32Array(o);
  for(let r=0;r<p;r++)sq[r*r%p]=1;
  for(let j=0,x=1;j<o;j++,x=x*4%p)z[j]=x;
  ps.push({p,o,sq,z});
}
const result={};let total=0;
for(const c of [11,12,14]){
  const B=2**c;const out={};
  for(let u=1;3*u<B;u+=8){
    if(9*u<=2*B)continue;
    total++;
    const D=u*(9*u-2*B),r=Math.floor(Math.sqrt(u));
    if(r*r===u){
      // V >= 2^((3c+8-c)/2)=2^(c+4), all larger V
      const V=2**(c+4),bound=Math.ceil(Math.sqrt(D));
      if(!(bound*V+2*r<V*V/2))throw Error('square bound');
      out[u]={square:r,bound,V};continue;
    }
    let exclusion=null;
    if(c%2===0){
      let n=u;
      for(let p=3;p*p<=n;p+=2){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}if(e%2&&ord(2,p)%2===0){exclusion={prime:p,valuation:e,order:ord(2,p)};break}}
      if(!exclusion&&n>1&&ord(2,n)%2===0)exclusion={prime:n,valuation:1,order:ord(2,n)};
    }
    if(exclusion){out[u]=exclusion;continue}
    const masks=ps.map(({p,o,sq,z})=>{const mask=Uint8Array.from(z,x=>sq[((D%p)*x+u)%p]);return {p,o,mask,count:mask.reduce((a,b)=>a+b,0)}}).sort((a,b)=>a.count*b.o-b.count*a.o);
    let vals=Array.from({length:M},(_,i)=>i),trace=[];
    for(const {p,o,mask} of masks){
      const next=vals.filter(j=>mask[j%o]);if(next.length<vals.length)trace.push([p,o,next.length]);vals=next;
      if(vals.length<=(c%2?1:0))break;
    }
    const expected=c===11?(u===465?[4,M-6]:[M-6]):[];
    if(JSON.stringify(vals)!==JSON.stringify(expected))throw Error('unexpected '+c+'/'+u+': '+vals);
    out[u]={D,trace,residues:vals};
  }
  result[c]=out;
}
if(total!==314)throw Error('coverage '+total);
const counts=Object.fromEntries(Object.entries(result).map(([c,o])=>[c,{total:Object.keys(o).length,squares:Object.values(o).filter(x=>x.square).length,order:Object.values(o).filter(x=>x.prime).length,modular:Object.values(o).filter(x=>x.trace).length}]));

console.log(JSON.stringify({result,counts,primeCount:ps.length,total},null,2));
