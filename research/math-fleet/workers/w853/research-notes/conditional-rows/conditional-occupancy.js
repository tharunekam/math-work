"use strict";
const {twoColumnMinors,logFloor}=require("./block-conditional-jensen");
function families(n,adjoint){
 const {P,C}=adjoint.allMinors(n),U=1000000000000n;
 const id=Array.from({length:n},(_,d)=>d);
 const models=Array.from({length:n-2},(_,k)=>({d:k+1,w:id.map(v=>v===k+1?v+1:v===k+2?v-1:v),
    log:0n,lo:id.map(()=>0n),hi:id.map(()=>0n)}));
 function credit(m,d,num,den){
   const x=U*num;m.lo[d]+=x/den;m.hi[d]+=(x+den-1n)/den;
 }
 let blocks=0,checked=0;
 for(let i=0;i+1<n;i+=2){
   const j=i+1,T=twoColumnMinors(n,i,j);let total=0n;blocks++;
   for(let k=0;k<n;k++)for(let l=k+1;l<n;l++){
     let a=Math.abs(i-k),b=Math.abs(j-l),c=Math.abs(i-l),d=Math.abs(j-k),x=a*b+c*d;
     if(!x)continue;
     const mass=T[k][l]*BigInt(x);total+=mass;
     for(const m of models){
       const u=m.w[a]*m.w[b],v=m.w[c]*m.w[d],y=u+v;
       if(y!==x)m.log+=mass*logFloor(y,x);
       if(u){const num=mass*BigInt(u),den=BigInt(y);credit(m,a,num,den);credit(m,b,num,den);}
       if(v){const num=mass*BigInt(v),den=BigInt(y);credit(m,c,num,den);credit(m,d,num,den);}
     }
   }
   if(total!==P)throw Error("two-row Laplace at "+[n,i]);checked++;
 }
 if(n%2)for(let k=0;k<n;k++){
   const d=n-1-k;if(!d)continue;const mass=BigInt(d)*C[n-1][k];
   for(const m of models){const y=m.w[d];if(y!==d)m.log+=mass*logFloor(y,d);credit(m,d,mass,1n);}
 }
 const out=[];
 for(const m of models){
   if(m.log<=0n)continue;
   let t=m.d+2>=n?n:n-1;while(t>m.d+2&&m.lo[t-1]>m.hi[t])t--;
   let count=1n;for(let k=2;k<=n-t;k++)count*=BigInt(k);
   const diff=[];for(let d=t;d+1<n;d++)diff.push(String((m.lo[d]-m.hi[d+1])/P));
   out.push({swap:[m.d,m.d+1],freeTail:t,labelings:String(count),logGain:String(m.log/P),adjacentOccupancyGaps:diff});
 }
 return {n,blocks,checked,logUnits:String(U),models:out};
}
module.exports={families};
if(require.main===module){const a=require("../../arithmetic/natural-adjoint"),out=[];for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)out.push(families(n,a));console.log(JSON.stringify(out,null,2));}
