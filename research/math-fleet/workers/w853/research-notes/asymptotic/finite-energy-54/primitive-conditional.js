"use strict";
const {visit}=require("./exact-energy-path"),unit=1000000;
const shifts=[-512,-256,-128,-96,-64,-48,-32,-24,-16,-12,-8,-6,-4,-3,-2,-1,0,1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512];
function primitive(n,r,i,mask){
 const m=n-1,old=Math.max(0,i-r);let p=old*(old+1)/2-i*(i+1)/2;
 for(let j=Math.max(1,i+1-r);j<=Math.min(m,i+r);j++)if(mask&(1<<(j-i-1+r)))p+=j;return p;
}
function table(n,L,g,local,penalty){
 if(!Array.isArray(local)||local.length!==n||!Number.isSafeInteger(penalty)||penalty<0)throw Error("local price");
 if(g.unit!==unit||n>100||!Number.isInteger(L)||L%2||L<2)throw Error("primitive input");
 const c=require("./energy-costs-capacity").pricesForVariance(n,L),j=require("./energy-costs-joint").pricesForVariance(n,L);
 if(c.w2.join()!==j.w2.join()||c.w3.join()!==j.w3.join())throw Error('raw weights mismatch');
 const m=n-1;let r=0;while((r+1)*(r+2)<=L)r++;
 const profiles=[Array(n).fill(0n),c.a,j.a];
 const k=shifts.length*profiles.length,score=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
   const v=new Float64Array(k);if(!i||!j||(i-j)**2+Math.abs(i-j)>L)return v;
   const diff=j-i,ss=diff*diff;
   for(let a=0;a<profiles.length;a++)for(let z=0;z<shifts.length;z++){
    const t=shifts[z],w=Number((t>=0?c.w3:c.w2)[i]),a0=Number(profiles[a][i]);
    const l=Number(local[i]),e=-2*l*diff*penalty;
    if(!Number.isSafeInteger(e))throw Error("local score width");
    const u=-2*a0*diff+Math.ceil(e/4)+Math.ceil(t*w/4)*ss;
    if(!Number.isSafeInteger(u)||Math.abs(u)>1e12)throw Error('edge score width');
    v[a*shifts.length+z]=u;
   }return v;
 }));
 let best=new Float64Array(k),peak=0,tops=0;
 const stats=visit(n,L,(i,keys,next,edges)=>{
   const b=new Float64Array(next.length*k);b.fill(-Infinity);const reward=new Int32Array(next.length),cache=new Map();
   for(let id=0;id<next.length;id++){
    const mask=Math.floor(next[id]/(L+1));let x=cache.get(mask);
    if(x===undefined){const p=primitive(n,r,i,mask);if(p<0||p>L/2)throw Error('primitive domain');peak=Math.max(peak,p);
     const z=i===m?0:g.diagTwice[i]*p*p+L*g.off[i]*p;
     if(!Number.isSafeInteger(5*z))throw Error('reward numerator');
     x=Math.ceil(5*z/(6*n*n));
     if(!Number.isSafeInteger(x)||x>2147483647||x< -2147483648||BigInt(x)*BigInt(6*n*n)<BigInt(5*z))throw Error('reward rounding');
     cache.set(mask,x);tops=Math.max(tops,Math.abs(x));}
    reward[id]=x;
   }
   for(let e=0;e<edges.length;e+=3){
    const a=edges[e]*k,d=edges[e+1],b0=d*k,s=score[i][edges[e+2]];
    for(let h=0;h<k;h++){const u=best[a+h]+s[h];if(u>b[b0+h])b[b0+h]=u;}
   }
   for(let j=0;j<next.length;j++)for(let h=0;h<k;h++)b[j*k+h]+=reward[j];
   best=b;
 });if((1e12+tops)*m>=Number.MAX_SAFE_INTEGER||stats.terminals!==1||best.length!==k||Array.from(best).some(x=>!Number.isSafeInteger(x)))throw Error('accumulated score width');
 return {n,L,unit,penalty,shifts,profiles:profiles.length,values:Array.from(best),peak,stats};
}
function bounds(row,lo,hi,gainMaximum){
 if(!Number.isSafeInteger(gainMaximum))throw Error("missing local maximum");const local=BigInt(row.penalty)*BigInt(gainMaximum)*BigInt(row.L);
 const f=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-f(-a,b);
 const n=BigInt(row.n),L=BigInt(row.L);if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo>hi)throw Error('ratio inputs');
 let mass=null;const gains=[];
 for(let k=0;k<row.profiles;k++){let gain=null;
  for(let j=0;j<row.shifts.length;j++){const shift=row.shifts[j],t=BigInt(shift),M=BigInt(row.values[k*row.shifts.length+j]),R=BigInt(shift>=0?lo:hi);
   if(k===0){const z=ceil(4n*M-t*R*L+local,4n);if(mass===null||z<mass)mass=z;}
   else{const z=f(t*R*L-4n*M-local,4n*L);if(gain===null||z>gain)gain=z;}
  }if(k)gains.push(Number(gain));}
 return {b2:[3n*mass,5n*n*n*BigInt(unit)],gains,empty:mass<0n};
}
module.exports={table,bounds,primitive};
