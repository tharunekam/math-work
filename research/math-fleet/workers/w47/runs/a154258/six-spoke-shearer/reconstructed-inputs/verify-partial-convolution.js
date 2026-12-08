"use strict";
const {ordinaryAndSquared,exactPacked,hull}=require("./verify-convolution-frontiers.js");
function partialProfile(support,mode,p,free){
 const D=support.reduce((a,b)=>a*b,1),d=free.reduce((a,b)=>a*b,1),fixed=D/d;
 if(free.some(q=>!support.includes(q))||!Number.isInteger(fixed)||new Set(free).size!==free.length)throw Error("partial mask");
 const first=ordinaryAndSquared(support,mode,p,false),other=ordinaryAndSquared(support,mode,p,true);
 const A=other.A.map(z=>Array.from({length:p},(_,i)=>i).filter(i=>z[i]));const fib=new Uint32Array(6*D+1);
 fib[1]=1;for(let i=2;i<fib.length;i++)fib[i]=(fib[i-1]+fib[i-2])%p;
 let c=1;while(c*c%p!==5)c++;const inv=power(c,p-2,p),alpha=((1+c)*((p+1)/2))%p,beta=(1-alpha+p)%p;
 function power(x,n,m){let v=1;while(n){if(n%2)v=v*x%m;x=x*x%m;n=Math.floor(n/2);}return v;}
 const phases=[];
 for(let j=0;j<6;j++){const points=new Int32Array(d+1).fill(-1),max=[0,0,0];let total=0;const witnesses=[[0,0],[0,0],[0,0]];
  for(let t=0;t<fixed;t++){const freq=new Uint8Array(p),ys=new Uint32Array(d);
   for(let k=0;k<d;k++){const i=6*(t+fixed*k)+j,w=fib[i];freq[w*w%p]++;
    const v=((power(alpha,i,p)-power(beta,i,p))*inv%p+p)%p;ys[k]=v*v%p;}
   const vec=[];for(let h=0;h<2;h++){const packed=exactPacked(first.A[h],freq,d),hist=new Uint32Array(p);
    for(const x of A[h])for(let k=0;k<d;k++){const s=x+ys[k];hist[s>=p?s-p:s]++;}
    for(let s=0;s<p;s++){if(hist[s]!==packed[s])throw Error("partial indexed vs packed counts");total+=hist[s];}
    vec.push(packed);}
   for(let s=0;s<p;s++){const a=vec[0][s],b=vec[1][s];points[a]=Math.max(points[a],b);
    if(a>max[0]){max[0]=a;witnesses[0]=[t,s];}if(b>max[1]){max[1]=b;witnesses[1]=[t,s];}if(a+b>max[2]){max[2]=a+b;witnesses[2]=[t,s];}}
  }
  if(total!==2*D*D)throw Error("partial conservation");
  phases.push({phase:j,maximum:max,witnesses,frontier:hull(points)});
 }
 return {support,mode,prime:String(p),free,fixed_classes:fixed,ordered_pairs_per_method:12*D*D,phases};
}
module.exports={partialProfile};
if(require.main===module){const fs=require("node:fs"),path=require("node:path");for(const f of process.argv.slice(2)){const r=JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),z=partialProfile(r.support,r.mode,Number(r.prime),r.free);if(JSON.stringify(r)!==JSON.stringify(z))throw Error("partial profile replay");console.log(r.prime,r.free,r.ordered_pairs_per_method);}}
