"use strict";

// Use the signed rank-two distance transfer from sparse-inner-minors.js.
// Reservations consist of nearby future vertices and the last few vertices
// at the far end of the path. Both sets are encoded only once when they meet.
function exact(n,f) {
 if(!Number.isInteger(n)||n<2||n>100||f.length!==n||f[0]!==0||
    f.some(x=>!Number.isInteger(x)||x<0||x>=n)||new Set(f).size!==n)throw Error("invalid labels");
 const special=[];for(let d=1;d<n;d++)if(f[d]!==d)special.push([d,BigInt(f[d]-d)]);
 // Locate the smallest reservations window. A changed distance d costs
 // d near bits or n-d fixed terminal bits.
 let near=0,tail=n,width=n+1;
 for(let a=0;a<n;a++) {
   let h=0;for(const [d] of special)if(d>a)h=Math.max(h,n-d);
   if(a+1+h<width){near=a;tail=h;width=a+1+h;}
 }
 const stride=n+2,block=stride**3,square=stride**2;
 if(width>16||2**(2*width)*block>=2**52)throw Error("endpoint transfer width too large");
 const masks=2**width,pop=new Uint8Array(masks);for(let m=1;m<masks;m++)pop[m]=pop[m>>>1]+(m&1);
 const small=Array.from({length:(n+2)**2},(_,i)=>BigInt(i));
 function table(i) {
   const a=[];for(let j=i;j<n;j++)if(j<=i+near||j>=n-tail)a.push(j);
   return a;
 }
 function put(map,key,value){if(value!==0n)map.set(key,(map.get(key)||0n)+value);}
 let start=new Map([[0,1n]]),peak=1;
 for(let i=0;i<n;i++){
   const list=table(i),next=table(i+1),advance=new Uint32Array(1<<list.length);
   const target=list.map(j=>{if(j===i)return 0;const index=next.indexOf(j);if(index<0)throw Error("lost reservation");return 1<<index;});
   for(let m=1;m<advance.length;m++){const low=m&-m;advance[m]=advance[m-low]|target[31-Math.clz32(low)];}
   const changes=special.filter(([d])=>i+d<n).map(([d,v])=>{const j=list.indexOf(i+d);if(j<0)throw Error("missing reachable endpoint");return [1<<j,v];});
   const mid=new Map(),end=new Map(),remaining=n-1-i;
   for(const [key,value] of start){
     if(!value)continue;
     const z=Math.floor(key/block),R=Math.floor(z/masks),C=z%masks;
     const base=key-z*block,k=Math.floor(base/square),c=base%stride;
     const l=k+pop[C]-pop[R];
     if(R&1){put(mid,key-masks*block,value);continue;}
     put(mid,key+square,-small[i]*value);put(mid,key+square+stride,value);
     if(l>c)put(mid,key,small[l-c]*value);
     if(c)put(mid,key-1,small[c*i]*value);
     for(const [bit,v] of changes)if(!(C&bit))put(mid,key+bit*block,v*value);
   }
   for(const [key,value] of mid){
     if(!value)continue;
     const z=Math.floor(key/block),R=Math.floor(z/masks),C=z%masks;
     const base=key-z*block,k=Math.floor(base/square),r=Math.floor(base/stride)%stride,c=base%stride;
     function emit(mr,mc,kk,rr,cc,v){
       const nr=advance[mr],nc=advance[mc],ll=kk+pop[nc]-pop[nr];
       if(kk<rr||ll<cc||kk+pop[nc]>remaining||ll+pop[nr]>remaining)return;
       put(end,(nr*masks+nc)*block+(kk*stride+rr)*stride+cc,v);
     }
     if(C&1){emit(R,C^1,k,r,c,value);continue;}
     emit(R,C,k,r,c,-small[i]*value);emit(R,C,k,r,c+1,value);
     if(k>r)emit(R,C,k-1,r,c,small[k-r]*value);
     if(r)emit(R,C,k-1,r-1,c,small[r*i]*value);
     for(const [bit,v] of changes)if(!(R&bit))emit(R|bit,C,k,r,c,v*value);
   }
   peak=Math.max(peak,start.size,mid.size,end.size);start=end;
 }
 return {permanent:String(start.get(0)||0n),near,tail,peak};
}
module.exports={exact};
