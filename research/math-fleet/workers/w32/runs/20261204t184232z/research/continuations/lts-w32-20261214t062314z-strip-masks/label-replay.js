function labelReplay(data,coords){
 const pop=x=>x===0?0:1+pop(x&(x-1));
 const cap=(r2,Q)=>{const q=BigInt(Q),r=BigInt(r2);let m=1;while(true){const d=BigInt(m)*q-4n*r;if(d>0n&&d*d>16n*r*q)return m;m++;}};
 let checks=0,strict=0,strictVsN=0,largestObserved=0,rows=[];
 for(const {id,A,B} of coords){
  const {ps,q,n,P,maxRadiusSq}=data.rows[id],bn=ps.length,N=1<<bn;
  const prods=Array.from({length:N},(_,s)=>ps.reduce((v,p,j)=>s&(1<<j)?v*p:v,1));
  const bounds=Array.from({length:N},(_,s)=>{
   let sum=0,old=0;
   for(let e=s;;e=(e-1)&s){
    sum+=(q-1)**pop(e)*cap(maxRadiusSq,P*prods[(N-1)^s]*prods[e]);
    old+=(q-1)**pop(e)*cap(maxRadiusSq,P*prods[e]);
    if(!e)break;
   }
   return [(2*q)**(bn-pop(s))*sum,(2*q)**(bn-pop(s))*old];
  });
  let rowChecks=0,rowStrict=0,max=0;
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X){
   const pin=new Map;
   for(const b of Y){const x=a[0]-b[0],y=a[1]-b[1],L=x*x-x*y+y*y;pin.set(L,(pin.get(L)||0)+1);}
   for(const [L,m] of pin){
    let s=0;for(let j=0;j<bn;j++)if(L%ps[j]===0)s|=1<<j;
    const [bound,old]=bounds[s];
    if(m>bound)throw Error("label cover cap");
    checks++;rowChecks++;if(bound<old){strict++;rowStrict++;}if(bound<Math.min(old,n))strictVsN++;
    max=Math.max(max,m);largestObserved=Math.max(largestObserved,m);
   }
  }
  rows.push({id,n,rowChecks,rowStrict,max,bounds});
 }
 return {checks,strict,strictVsN,largestObserved,rows};
}
const fs=require('fs');console.log(JSON.stringify(labelReplay(JSON.parse(fs.readFileSync('results.json')),JSON.parse(fs.readFileSync('coordinates.json'))),null,2));
