"use strict";
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
const sum=l=>l.reduce((a,b)=>a+b,0n),max=l=>l.reduce((a,b)=>a>b?a:b,0n),min=(a,b)=>a<b?a:b;
let sample=0,translations=0,centers=0,nz=0,strict=0,empty=0;let deep=null;
function check(n,p,candidate){
  const arr=fn=>Array.from({length:p},(_,i)=>fn(i)), mod=x=>(x%p+p)%p;
  const m=n.map(sum),N=sum(m);
  const B=m.filter(x=>x>0n).reduce(lcm,1n),D=B*B,D2=D*D;
  const pi=n.map((v,x)=>v.map((t,i)=>m[x]?t*(B/m[x]):(i?0n:B)));
  const kernel=arr(t=>sum(arr(x=>m[x]*m[mod(x+t)])));
  const graph=arr(t=>arr(v=>sum(arr(x=>sum(arr(u=>n[x][u]*n[mod(x+t)][mod(u+v)]))))));
  const C=sum(kernel.map(s=>s*s)),bad=C-sum(graph.map(gs=>sum(gs.map(a=>a*a))));
  if(m.some(x=>x===0n))empty++;
  const profiles=[];for(let d=0;d<p;d++){
    const tr=arr(x=>min(m[x],m[mod(x+d)])),dif=arr(x=>arr(v=>sum(arr(u=>pi[x][u]*pi[mod(x+d)][mod(u+v)]))));
    const sig=max(m.map((u,x)=>abs(u-m[mod(x+d)])));
    let point=0n;for(let x=0;x<p;x++)for(let y=0;y<p;y++){
      const collision=sum(arr(v=>dif[x][v]*dif[y][v]));
      point+=tr[x]*tr[y]*kernel[mod(y-x)]*(D2-collision);
    }
    if(point>2n*bad*D2)throw Error("unrestricted uniform transportation");
    if(point>0n)nz++;if(point<2n*bad*D2)strict++;
    let centerSum=0n,mo=0n;const eps=[];
    for(let t=0;t<p;t++){
      const L=arr(x=>tr[x]*m[mod(x+t)]),W=arr(x=>m[x]*m[mod(x+t)]),T=sum(W);
      const vector=arr(v=>sum(arr(x=>L[x]*dif[x][v]))), original=arr(v=>sum(arr(x=>W[x]*dif[x][v])));
      centerSum+=sum(L)**2n*D2-sum(vector.map(x=>x*x));
      const def=T*(T*D-max(original));mo+=def*D;eps.push(def);centers++;
    }
    if(centerSum!==point)throw Error("positive mixture of exact rank-one center weights");
    if(mo>(2n*bad+2n*sig*N**3n)*D2)throw Error("global center-mode variance");
    translations++;profiles.push(eps);
  }
  if(candidate){
    if(bad*(1n<<43n)>C)throw Error("outside near-total threshold");
    const epsilon=1n<<43n;
    const dy=arr(d=>max(m.map((v,i)=>abs(m[mod(i+d)]-v)))*16n*epsilon*BigInt(p)<=N);
    const witness=arr(t=>({t,r:kernel[t],errors:sum(profiles.filter((_,d)=>dy[d]).map(x=>x[t]))})).find(v=>2n*BigInt(p)*v.r>=N*N && v.errors*epsilon<=6n*BigInt(dy.filter(Boolean).length)*v.r*v.r*D);
    if(!witness)throw Error("single center for every frequent modulus");
    deep={p,minimumTrueOutputWeight:(1n<<60n).toString(),actualTotalBad:bad.toString(),actualTotalBalancings:C.toString(),certifiedNumeratorOver2Power43:((C-bad)*epsilon/C).toString(),commonCenter:witness.t,uniformSteps:dy.filter(Boolean).length};
  }
  sample++;
}
for(const p of [3,5,7])for(let s=1;s<=32;s++){
  const n=Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>
    BigInt(((x*37+y*71+s*13+x*y*3+s*y*y)%19)%5===0?((s+2*x+y)%4)+1:0)));
  check(n,p,false);
}
const p=7,q=1n<<60n;
const near=Array.from({length:p},(_,x)=>Array.from({length:p},(_,v)=>v===(3*x+2)%p?q:v===(x*x+1)%p?1n:0n));check(near,p,true);
console.log(JSON.stringify({arbitraryMultifunctions:sample,allPhysicalTranslations:translations,fullCenterMixtures:centers,positiveTransportDefects:nz,strictDominationChecks:strict,examplesWithEmptyPhysicalFibers:empty,belowPrintedErrorThreshold:deep},null,2));
