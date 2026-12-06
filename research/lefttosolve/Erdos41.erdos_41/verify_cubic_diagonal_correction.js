"use strict";
function check(ok,why) { if(!ok)throw Error(why); }
function divides(q,U,V,W) {
  for(let x=0;x<q;x++) if(((x*x*x-U*x*x-V*x-W)%q+q)%q===0)return true;
  return false;
}
function field(q) {
  const v=q*q*q-1;
  for(let U=0;U<q;U++)for(let V=0;V<q;V++)for(let W=1;W<q;W++) {
    if(divides(q,U,V,W))continue;
    let a=1,b=0,c=0,e=0,res=[];
    do {
      if(b===1&&c===0)res.push(e);
      [a,b,c]=[(W*c)%q,(a+V*c)%q,(b+U*c)%q];e++;
    } while(e<=v && !(a===1&&b===0&&c===0));
    if(e!==v)continue;
    check(res.length===q,"wrong Bose chart length");
    const sums=new Set();
    for(let i=0;i<q;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
      const s=(res[i]+res[j]+res[k])%v;check(!sums.has(s),"modular collision");sums.add(s);
    }
    return {v,res,triples:sums.size};
  }
  throw Error("no primitive cubic");
}
let rng=16777259;
function random(K) { rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*K); }
function trial(chart,k) {
  const {v,res}=chart,H=8**k*v,t=2*Math.floor(res.length/(2*k)),n=k*t;
  const a=[],r=[],side=[];
  for(let j=0;j<k;j++)for(let l=0;l<t;l++) {
    const i=j*t+l,p=res[i],right=l%2===1,z=right?(v-p)%v:p;
    r[i]=(8**j+random(8**j))*v+z;side[i]=right;a[i]=right?H-r[i]:r[i];
    check(a[i]%v===p,"residue changed");
  }
  const order=r.map((_,i)=>i).sort((i,j)=>r[i]-r[j]||i-j);
  let L=2*n*(n-1)*(n-2)/6,delta=0,left=0,right=0,T=0,inside=0;
  for(let i=0;i<n;i++) {
    L-=Math.floor(i*i/4);
    delta+=Math.floor(i*i/4)-left*right;
    if(side[order[i]])right++;else left++;
  }
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let h=0;h<j;h++){
    const big=Math.max(r[i],r[j],r[h]);if(2*big<=r[i]+r[j]+r[h])T++;
    for(const z of [a[i]+a[j]-a[h],a[j]+a[h]-a[i],a[h]+a[i]-a[j]])if(0<=z&&z<=H)inside++;
  }
  check(inside<=L+delta+T,"ticket decomposition failed");
  return {n,L,inside};
}
let fields=0,grids=0,lifts=0,modularTriples=0,largestN=0,maxScaledGain=0;
for(const q of [7,11,13,17,19,23,31,43]) {
  const f=field(q);fields++;modularTriples+=f.triples;
  for(let k=1;k<=Math.min(8,Math.floor(q/2));k++) {
    let best=Infinity,n=0,L=0;
    for(let j=0;j<10;j++) {const a=trial(f,k);n=a.n;L=a.L;best=Math.min(best,a.inside);lifts++;}
    check((best-L)*k*k<=n**3,"finite correction missed");
    maxScaledGain=Math.max(maxScaledGain,(best-L)*k*k/n**3);
    largestN=Math.max(largestN,n);grids++;
  }
}
console.log(JSON.stringify({fields,grids,lifts,modularTriples,largestN,maxScaledGain}));
