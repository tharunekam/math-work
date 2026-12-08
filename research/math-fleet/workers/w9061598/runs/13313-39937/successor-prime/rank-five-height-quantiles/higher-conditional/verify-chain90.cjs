"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function chainWindows(low,lo,hi,bits=90){
 const step=39936n,T=(1n<<BigInt(bits))-1n,V=(1n<<163n)-1n,F=1n<<400n;
 let A=4194304n,B=4196191n;for(const p of low.map(BigInt)){A*=p+1n;B*=p;}
 const maxK=(hi-lo)/step,paths=[];
 function domain(s){
  function property(k,upper){
   const r=lo+k*step,q=4n*r-1n;let u=A*(q+1n),d=B*q;
   for(const [a,c]of s){const x=a*r-c;u*=x+1n;d*=x;}
   if(!upper)return u<d;
   return u*(F+1n)**5n*(r*r+1n)*(V+1n)*(T+1n)**BigInt(12-s.length)
       >=d*F**5n*r*r*V*T**BigInt(12-s.length);
  }
  // Strict partial products decrease with r; possible whole products do too.
  if(!property(maxK,false)||!property(0n,true))return;
  let l=-1n,h=maxK;while(l+1n<h){const k=(l+h)/2n;if(property(k,false))h=k;else l=k;}
  let p=0n,q=maxK+1n;while(p+1n<q){const k=(p+q)/2n;if(property(k,true))p=k;else q=k;}
  if(s.length){const [a,c]=s.at(-1);const top=(T-1n+c)/a;
   if(top<lo)return;const rk=(top-lo)/step;if(rk<p)p=rk;
  }
  if(h<=p)paths.push({chain:s.map(([a,c])=>[Number(a),Number(c)]),first:String(h),last:String(p)});
 }
 function rec(s){domain(s);if(s.length===12)return;
  if(!s.length){rec([[26626n,1n]]);return;}
  const [a,c]=s.at(-1);
  for(let m=2n;m*(a*lo-c)-1n<T;m*=4n)rec([...s,[a*m,c*m+1n]]);
 }
 rec([]);const intervals=paths.map(z=>[BigInt(z.first),BigInt(z.last)]).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 const disjoint=[];for(const [x,y]of intervals){if(!disjoint.length||x>disjoint.at(-1)[1]+1n)disjoint.push([x,y]);else if(y>disjoint.at(-1)[1])disjoint.at(-1)[1]=y;}
 const total=disjoint.reduce((s,[x,y])=>s+y-x+1n,0n);
 return {paths,disjoint:disjoint.map(p=>p.map(String)),rawCount:String(total),last:String(lo+step*disjoint.at(-1)[1])};
}
function chainResidues(paths,lo,ps){
 const D=ps.reduce((a,b)=>a*b,1),arr=paths.map(q=>({...q,first:Number(q.first),last:Number(q.last)})).sort((a,b)=>a.first-b.first);
 const W=Math.ceil(arr.length/32),masks=ps.map(p=>Array.from({length:p},(_,k)=>{
  const r=(Number(lo%BigInt(p))+(39936%p)*k)%p;if(r===0||(4*r-1)%p===0)return null;
  const b=new Uint32Array(W);arr.forEach((q,i)=>{if(q.chain.every(([a,c])=>((a%p)*r-c%p)%p!==0))b[i>>5]|=1<<(i&31);});return b;
 }));
 let total=0,raw=0,classes=0,maxClass=-1,last=-1;const sub=new Array(ps.length);
 for(let i=0;i<D;i++){
  let ok=true;for(let j=0;j<ps.length;j++){sub[j]=masks[j][i%ps[j]];if(sub[j]===null){ok=false;break;}}if(!ok)continue;
  classes++;let end=-1,ct=0;
  for(let w=0;w<W;w++){
   let z=sub[0][w];for(let j=1;j<sub.length&&z;j++)z&=sub[j][w];
   while(z){const bit=31-Math.clz32(z&-z),x=arr[32*w+bit];z=(z&(z-1))>>>0;
    const l=Math.ceil((x.first-i)/D),h=Math.floor((x.last-i)/D);if(h<l)continue;
    raw+=h-l+1;if(h>end){ct+=h-Math.max(l-1,end);end=h;}
   }
  }
  total+=ct;if(end>=0&&i+D*end>last){last=i+D*end;maxClass=i;}
 }
 return {primes:ps,period:D,classes,candidateChains:paths.length,withMultiplicity:raw,union:total,lastIndex:last,lastR:String(lo+39936n*BigInt(last)),lastClass:maxClass};
}
function checkResidues(paths,lo,ps,first,stop){
 const D=ps.reduce((a,b)=>a*b,1),arr=paths.map(q=>({...q,first:Number(q.first),last:Number(q.last)})).sort((a,b)=>a.first-b.first);
 const W=Math.ceil(arr.length/32),masks=ps.map(p=>Array.from({length:p},(_,k)=>{
  const r=(Number(lo%BigInt(p))+(39936%p)*k)%p;if(r===0||(4*r-1)%p===0)return null;
  const b=new Uint32Array(W);arr.forEach((q,i)=>{if(q.chain.every(([a,c])=>((a%p)*r-c%p)%p!==0))b[i>>5]|=1<<(i&31);});return b;
 }));
 const N=2n**3328n+1n,den=(2n**256n+1n)*13313n*39937n,C=N/den;
 if(C*den!==N)throw Error("inexact cyclotomic factorization");
 const stride=39936n*BigInt(D),base10=1000000n,decimal=C.toString(),chunks=[];
 for(let e=decimal.length;e>0;e-=6)chunks.unshift(BigInt(decimal.slice(Math.max(0,e-6),e)));
 if(first<0||stop>D||first>=stop)throw Error("invalid residue slice");
 const hits=[],samples=[];let checksum=0n;
 let total=0,raw=0,classes=0,maxClass=-1,last=-1;const sub=new Array(ps.length);
 for(let i=first;i<stop;i++){
  let ok=true;for(let j=0;j<ps.length;j++){sub[j]=masks[j][i%ps[j]];if(sub[j]===null){ok=false;break;}}if(!ok)continue;
  classes++;let end=-1,ct=0;
  for(let w=0;w<W;w++){
   let z=sub[0][w];for(let j=1;j<sub.length&&z;j++)z&=sub[j][w];
   while(z){const bit=31-Math.clz32(z&-z),x=arr[32*w+bit];z=(z&(z-1))>>>0;
    const l=Math.ceil((x.first-i)/D),h=Math.floor((x.last-i)/D);if(h<l)continue;
    raw+=h-l+1;if(h>end){const a=Math.max(l,end+1),len=h-a+1;
     const firstK=BigInt(i)+BigInt(D)*BigInt(a);
     let r=lo+39936n*firstK;
     if(samples.length<8&&i%17===0){let residue=0n;for(const chunk of chunks)residue=(residue*base10+chunk)%r;
      if(C%r!==residue||N%r!==residue*(den%r)%r)throw Error("independent remainder mismatch");
      samples.push({k:String(firstK),r:String(r),residue:String(residue)});}
     const count=BigInt(len);checksum=(checksum+count*(2n*firstK+BigInt(D)*(count-1n))/2n)&((1n<<64n)-1n);
     for(let j=0;j<len;j++,r+=stride)if(C%r===0n)hits.push({k:String(firstK+BigInt(D)*BigInt(j)),r:String(r)});
     ct+=len;end=h;}
   }
  }
  total+=ct;if(end>=0&&i+D*end>last){last=i+D*end;maxClass=i;}
 }
 return {first,stop,hits,samples,checksum:String(checksum),primes:ps,period:D,classes,candidateChains:paths.length,withMultiplicity:raw,union:total,lastIndex:last,lastR:String(lo+39936n*BigInt(last)),lastClass:maxClass};
}

function verify(){
 const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const row=read("lower-r63-0-199.json")[133],lo=13014351736390810625n,hi=13025329169793660929n;
 const ps=[5,7,11,17,19,23],steps=24,D=2860165;
 const windows=chainWindows(row.low,lo,hi),filtered=chainResidues(windows.paths,lo,ps);
 assert.deepEqual({...windows,filtered},read("chain90-windows.json"));
 let total=0,next=0,controls=0;
 for(let start=0;start<steps;start+=4){
  const ref=read("chain90-direct-k-"+start+"-"+(start+3)+".json");
  for(const q of ref){
   assert.equal(q.first,next);
   const actual=checkResidues(windows.paths,lo,ps,q.first,q.stop);
   assert.deepEqual(actual,q);assert.equal(actual.hits.length,0);assert.equal(actual.samples.length,8);
   total+=actual.union;controls+=actual.samples.length;next=actual.stop;
  }
 }
 assert.equal(next,D);assert.equal(total,filtered.union);assert.equal(total,165097460);
 console.log("E1052_SUPPORT45_R_LT_2_63",windows.paths.length,"chains",windows.disjoint.length,
  "disjoint intervals",total,"distinct candidates, zero divisors;",controls,"independent remainder controls");
}
if(require.main===module)verify();
module.exports={chainWindows,chainResidues,checkResidues,verify};
