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


function dyadicSegments(k,spans,N,P){const intercept=k*N-P;const result=[];let removed=0;
 function keep(a,b){if(a>b)return;const prev=result.at(-1);if(prev&&prev[1]+1===a)prev[1]=b;else result.push([a,b]);}
 for(const [lo,hi] of spans){
  let start=lo;
  const through=x=>Math.floor((x-intercept)/k);
  keep(lo,Math.min(hi,through(2)));start=Math.max(lo,through(2)+1);
  for(let e=2;start<=hi && e<=53;e++){
   const stop=Math.min(hi,through(2**e));if(start>stop)continue;
   const a=start,b=stop;start=stop+1;
   // A survivor needs (m+1)e > k*m+intercept-1.
   const slope=e-k, rhs=intercept-e-1;
   let l=a,r=b;
   if(slope>0)l=Math.max(l,Math.floor(rhs/slope)+1);
   if(slope<0)r=Math.min(r,Math.ceil(rhs/slope)-1);
   if(slope===0&&rhs>=0)r=l-1;
   const saved=Math.max(0,r-l+1);removed+=b-a+1-saved;keep(l,r);
  }
  if(start<=hi)throw Error("positive exponent bound not covered");
 }
 return {spans:result,removed};
}

const assert=require('node:assert/strict');
const fs=require('node:fs'), path=require('node:path');
const base=JSON.parse(fs.readFileSync(path.join(__dirname,'coverage.json'),'utf8'));
const wheel=model(30030), anchors=[[13,6],...pcAnchors], rows=[];
for(const r of base.rows){
 const before=r.with_forward.residual_intervals, out=dyadicSegments(r.k,before,1322164,20868473);
 const first=countRow(wheel,r.k,out.spans,anchors,1322164,20868473,13);
 const second=independentlyCount(wheel,r.k,out.spans,anchors,1322164,20868473,13);
 assert.equal(first.remaining,second);
 rows.push({k:r.k,dyadic_removed:out.removed,remaining:first.remaining,intervals:out.spans});
}
let control=0;
for(let k=1;k<=24;k++)for(const N of [0,1,5,9,103])for(const P of [0,7,13,77,190]){
 const spans=[[1,201],[314,552]], got=dyadicSegments(k,spans,N,P);
 for(const [a,b] of spans)for(let m=a;m<=b;m++){
  let y=Math.max(0,k*(m+N)-P),bits=0,power=1;
  while(power<y){power*=2;bits++;}
  const reject=y>2 && (m+1)*bits<=y-1;
  assert.equal(got.spans.some(([lo,hi])=>lo<=m&&m<=hi),!reject);
  control++;
 }
}
const remaining=rows.reduce((n,r)=>n+r.remaining,0);
console.log(JSON.stringify({remaining,excluded:base.total_pairs-remaining,dyadic_removed:rows.reduce((n,r)=>n+r.dyadic_removed,0),closed:rows.filter(x=>!x.remaining).map(x=>x.k),rows,control},null,2));
