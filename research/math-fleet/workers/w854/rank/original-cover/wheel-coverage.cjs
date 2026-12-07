'use strict';
const Qs = [2,6,30,210,2310,30030];
const pcAnchors = [[28006150079,1217243858],[204778727327,8190661670],[555157672301,21351698638],[11092009835083,382482495196],[30110134441897,1003670521508]];
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function model(Q) {
  const prefix=new Uint32Array(Q+1);
  for(let n=1;n<=Q;n++) prefix[n]=prefix[n-1]+(gcd(n,Q)===1?1:0);
  const phi=prefix[Q]; return {Q,phi,count(x){return Math.floor(x/Q)*phi+prefix[x%Q]}};
}
function constrain(initial,delta,bound,last) {
  if(delta>0) return [0,Math.min(last,Math.floor((bound-initial)/delta))];
  if(delta<0) return [Math.max(0,Math.ceil((initial-bound)/(-delta))),last];
  return [0, initial<=bound ? last : -1];
}
function countRow(w,k,segments,anchors,offset,shift,maxPrime) {
  const {Q,phi,count}=w, am=k*offset-shift, slopes=k*phi-Q;
  const z=m=>k*m+am;
  let total=0, simpleTotal=0;
  for(const [lo,hi] of segments){
    if(lo<=maxPrime)throw Error('exceptional low-index range needs a separate check');
    const cap=hi+1,positive=Math.max(lo,Math.floor((maxPrime-am)/k)+1);
    const stops=new Set([positive,cap]); if (positive>=cap)continue;
    for(const [X,M] of anchors){
      for(const point of [Math.floor((X-am)/k)+1,M+1]) if(positive<point && point<cap)stops.add(point);
    }
    const levels=[...stops].sort((a,b)=>a-b);
    for(let j=0;j+1<levels.length;j++){
      const a=levels[j],b=levels[j+1]-1, sz=b-a+1;
      const need=anchors.map(([X,M])=>({low:z(a)<=X, threshold:count(X)-M}));
      for(let i=0;i<Math.min(Q,sz);i++) {
        const m=a+i, v=z(m);
        if(gcd(v,Q)!==1)continue;
        const tmax=Math.floor((b-m)/Q), start=count(v)-m;
        simpleTotal+=tmax+1;
        let lower=0,upper=tmax;
        for(const {low,threshold} of need){
          const [u,t]=low?constrain(start,slopes,threshold,tmax):constrain(-start,-slopes,-threshold,tmax);
          lower=Math.max(lower,u);upper=Math.min(upper,t);
          if(upper<lower)break;
        }
        total+=Math.max(0,upper-lower+1);
      }
    }
  }
  return {remaining:total,remainingResiduesOnly:simpleTotal};
}
function brute(w,k,pieces,A,N,P,lastPrime){
 let count=0, simple=0;for(const [l,h] of pieces)for(let m=l;m<=h;m++){
   const y=k*(m+N)-P;if(y<=lastPrime||gcd(y,w.Q)!==1)continue;
   simple++;
   if(A.every(([X,M])=> y<=X ? w.count(y)-m<=w.count(X)-M : w.count(y)-m>=w.count(X)-M))count++;
 }return {remaining:count,remainingResiduesOnly:simple};
}

function independentlyCount(w,k,spans,anchors,N,P,L){
 const {Q,count}=w; const z=m=>k*(m+N)-P; let total=0;
 function boundary(last,f){let lo=0,hi=last+1;while(lo<hi){const mid=Math.floor((lo+hi)/2);if(f(mid))hi=mid;else lo=mid+1;}return lo;}
 for(const [lo,hi] of spans){
   const breaks=new Set([lo,hi+1]);
   for(const x of [L,...anchors.map(a=>a[0])]){
     const t=Math.floor((x+P)/k)-N+1;if(lo<t&&t<=hi)breaks.add(t);
   }
   const points=[...breaks].sort((a,b)=>a-b);
   for(let j=0;j<points.length-1;j++){
    const a=points[j],b=points[j+1]-1;
    if(z(a)<=L)continue;
    for(let first=a;first<=Math.min(b,a+Q-1);first++){
     const z0=z(first); if(w.count(z0)===w.count(z0-1))continue;
     const last=Math.floor((b-first)/Q);
     let l=0,r=last;
     for(const [X,M] of anchors){
      const f=t=>{let m=first+t*Q,y=z(m);return y<=X ? M-m<=count(X)-count(y) : m-M<=count(y)-count(X)};
      const left=f(0),right=f(last);
      if(!left&&!right){r=-1;break;}
      if(!left)l=Math.max(l,boundary(last,f));
      if(!right)r=Math.min(r,boundary(last,t=>!f(t))-1);
      if(l>r)break;
     }
     total+=Math.max(0,r-l+1);
    }
   }
 }
 return total;
}

const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const original=JSON.parse(fs.readFileSync(path.join(__dirname,'coverage.json'),'utf8'));
const summary=[];
for(const [Q,L,smallRank] of [[2,2,1],[6,3,2],[30,5,3],[210,7,4],[2310,11,5],[30030,13,6]]){
 const w=model(Q), anchors=[[L,smallRank],...pcAnchors];
 const rows=original.rows.map(r=>{
   const spans=r.with_forward.residual_intervals;
   const got=countRow(w,r.k,spans,anchors,1322164,20868473,L);
   const independent=independentlyCount(w,r.k,spans,anchors,1322164,20868473,L);
   assert.equal(got.remaining,independent);
   return {k:r.k,...got};
 });
 summary.push({Q,phi:w.phi,baseAnchor:[L,smallRank],remaining:rows.reduce((n,e)=>n+e.remaining,0),
  residuesOnly:rows.reduce((n,e)=>n+e.remainingResiduesOnly,0),closed:rows.filter(e=>e.remaining===0).map(e=>e.k),rows});
}
const primes=[];
for(let n=2;n<=70000;n++){let prime=true;for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break;}}if(prime)primes.push(n);}
function pi(x){let l=0,r=primes.length;while(l<r){const m=Math.floor((l+r)/2);if(primes[m]<=x)l=m+1;else r=m;}return l;}
let checked=0, actualEqualities=0;
for(const {Q,baseAnchor:[L]} of summary){
 const w=model(Q),A=[L,19,72,107,574,1957,8000].map(x=>[x,pi(x)]);
 for(let k=1;k<=19;k++)for(const N of [0,11,31,136])for(const P of [0,15,32,941]){
   const spans=[[L+1,L+90],[L+100,L+213]];
   assert.deepEqual(countRow(w,k,spans,A,N,P,L),brute(w,k,spans,A,N,P,L));
   for(const [lo,hi] of spans)for(let m=lo;m<=hi;m++){
    const y=Math.max(0,k*(m+N)-P);
    if(y===primes[m-1]){
      actualEqualities++;
      assert(y>L && gcd(y,Q)===1);
      assert(A.every(([X,M])=>y<=X?M-m<=w.count(X)-w.count(y):m-M<=w.count(y)-w.count(X)));
    }
    checked++;
   }
 }
}
console.log(JSON.stringify({domain:original.domain,total_pairs:original.total_pairs,checked,actualEqualities,summary},null,2));
