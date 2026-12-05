'use strict';
// Exact finite obstruction to a cover by K distinct odd primes.
// Generation is exact in JavaScript's safe-integer range. Miller–Rabin chooses
// probable primes for factorization. The optional Lucas check certifies every
// prime factor actually encountered, using complete factorizations of p - 1.
const generate = (height,parity,F,certificateOnly=false)=>{
 if(!Number.isSafeInteger(height)||height<10||height>1e15||![0,1].includes(parity)||!Number.isInteger(F)||F<1)throw Error("Invalid shift sample");
 const fib=[1,2];while(fib.at(-1)<height)fib.push(fib.at(-1)+fib.at(-2));
 const shift=new Set();for(const s of fib)for(const t of fib)if(s<=height&&t<=(height-s)/t&&(s%2||t%2)&&((s+t*t)%2!==parity))shift.add(s+t*t);
 const a=[...shift].sort((x,y)=>x-y),m=a.length;
 const diffs=new Set();for(let i=0;i<m;i++)for(let j=i+1;j<m&&Math.floor(i*F/m)===Math.floor(j*F/m);j++){let d=a[j]-a[i];while(!(d%2))d/=2;diffs.add(d)}
 const small=[],B=Math.min(1e6,Math.floor(Math.sqrt(a.at(-1)-a[0])));let sieve=new Uint8Array(B+1);for(let i=3;i<=B;i+=2)if(!sieve[i]){small.push(i);if(i*i<=B)for(let j=i*i;j<=B;j+=2*i)sieve[j]=1;}
 const prime=new Set();function gcd(a,b){while(b){let r=a%b;a=b;b=r}return a}
 function isPrime(n){if(n<2n)return false;let d=n-1n,i=0;while(d%2n===0n){i++;d/=2n}
   for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%n===0n)continue;let v=1n,k=d,t=a%n;
   while(k){if(k%2n)v=v*t%n;t=t*t%n;k/=2n}if(v===1n||v===n-1n)continue;let pass=false;for(let j=1;j<i;j++){v=v*v%n;if(v===n-1n){pass=true;break}}if(!pass)return false}return true}
 function split(n){for(let c=1n;;c++){let x=2n,y=2n,g=1n;while(g===1n){x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;g=gcd(x>y?x-y:y-x,n)}if(g!==n)return g}}
 function insert(d){if(d===1n)return;if(isPrime(d)){prime.add(Number(d));return}const p=split(d);insert(p);insert(d/p)}
 const trial=small.filter(p=>p<=1300);
 for(let x of diffs){for(const p of trial){if(p*p>x)break;if(x%p)continue;prime.add(p);do{x/=p}while(!(x%p))}
   if(x<1301*1301){if(x>1)prime.add(x)}else insert(BigInt(x));}
 if(certificateOnly){
const certified=new Set([2]);let checks=0,maxBase=0;
function fPow(a,e,m){let r=1n;while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n}return r}
function prove(p) {
 if(certified.has(p))return;
 let d=p-1;const fac=new Set;for(const q of [2,...trial]){if(q*q>d)break;if(d%q)continue;fac.add(q);do{d/=q}while(!(d%q))}
 function add(q){if(q===1n)return;if(isPrime(q)){fac.add(Number(q));return}const r=split(q);add(r);add(q/r)}
 if(d>1)add(BigInt(d));const mod=BigInt(p),phi=mod-1n;
 let rem=p-1;for(const q of fac){prove(q);while(rem%q===0)rem/=q;let ok=false;
  for(let j=2;j<110;j++){const b=BigInt(j);if(fPow(b,phi,mod)===1n&&gcd((fPow(b,phi/BigInt(q),mod)+mod-1n)%mod,mod)===1n){ok=true;maxBase=Math.max(maxBase,j);break}}
  if(!ok)throw Error("uncertified "+p+" q "+q);checks++}
 if(rem!==1)throw Error("incomplete factorization "+p);certified.add(p)
}for(const p of prime)prove(p);return {parity,height,F,differences:diffs.size,candidates:prime.size,certified:certified.size,checks,maxBase};
}
const classes=[];for(const q of [...prime].sort((a,b)=>a-b)){let groups=new Map;
   for(let i=0;i<m;i++){const r=a[i]%q,bucket=groups.get(r);if(bucket)bucket.push(i);else groups.set(r,[i]);}
   let hits=[...groups.values()].filter(v=>v.length>F).sort((a,b)=>b.length-a.length);if(hits.length)classes.push([q,hits])}
 return {height,parity,F,n:m,classes,ndiffs:diffs.size,ncandidates:prime.size,largest:a.at(-1)};};

// In descending gain order the nested upper bounds form a laminar matroid.
// Every unused slot may cover any F active shifts. The weighted variant uses
// the largest (K-j)*F active weights for its free part when j explicit primes
// are selected. Every branch bound is an integer covering inequality.
const search = (D,K,thr,prefix,useWeights=false,limit=Infinity,periodMap=null)=>{
 const {n,F}=D,W=Math.ceil(n/32),full=new Uint32Array(W).fill(0xffffffff);if(n%32)full[W-1]=2**(n%32)-1;
 function bits(v){v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return Math.imul((v+(v>>>4))&0x0f0f0f0f,0x01010101)>>>24}
 function hit(a,c){let v=0;if(c.ix.length<W/2){for(const i of c.ix)v+=(a[i>>>5]>>>(i%32))&1;}else for(let j=0;j<W;j++)v+=bits(a[j]&c.mask[j]);return v;}
 function drop(a,b,c){for(let j=0;j<W;j++)b[j]=a[j]&~c.mask[j];}
 const rows=D.classes.map(([q,css])=>({q,b:thr.reduce((a,t)=>a+Number(q>=t),0),css:css.map(ix=>{const mask=new Uint32Array(W);for(const i of ix)mask[i>>>5]|=1<<(i%32);return {mask,ix,sz:ix.length}})}));
 const factors=[...new Set(rows.flatMap(r=>(periodMap?.[r.q]??[]).filter(q=>q>=5)))].sort((a,b)=>a-b);
 if(factors.length>30||factors.some(q=>q>2*K))throw Error("base period restriction missing");
 const usage=factors.map(()=>0);
 for(const r of rows){r.actions=[];r.periodMask=0;for(const q of periodMap?.[r.q]??[])if(q>=5){const j=factors.indexOf(q);r.periodMask|=1<<j;r.actions.push(j)}}
 function touch(r,delta){for(const j of r.actions)usage[j]+=delta}
 function constraints(used){let need=0,banned=0;
   for(let j=0;j<factors.length;j++){const bound=K-Math.ceil(factors[j]/2);
    if(usage[j]>0 && used-usage[j]>=bound)need|=1<<j;
    if(usage[j]===0 && used>bound)banned|=1<<j;
   }return [need,banned];
 }
 function canUse(r,condition){return (r.periodMask&condition[0])===condition[0]&&!(r.periodMask&condition[1])}
 const fits=(b,x)=>!(b<1&&x[0]<1||b<2&&x[1]<1||b<3&&x[2]<1);
 const take=(b,x)=>[x[0]-(b<1),x[1]-(b<2),x[2]-(b<3)];
 function bound(sorted,i,k,x){let a=x[0],b=x[1],c=x[2],v=k*F;
   for(;i<sorted.length&&k;i++){const z=sorted[i].r.b;
   if(z<1&&a<=0||z<2&&b<=0||z<3&&c<=0)continue;
   if(z<1)--a;if(z<2)--b;if(z<3)--c;
   v+=sorted[i].g;--k}return v}
 function weightedCut(a,n,k,x,live){
  const active=[];for(let i=0;i<D.n;i++)if((a[i>>>5]>>>(i%32))&1)active.push(i);
  const w=new Int32Array(D.n),load=new Int32Array(D.n);for(const i of active)w[i]=256;
  for(let it=0;it<(useWeights==='deep'?16:12);it++){
    const ranked=[],ordered=active.slice().sort((i,j)=>w[j]-w[i]), sums=[0];for(const i of ordered)sums.push(sums.at(-1)+w[i]);
    let total=sums.at(-1);
    for(const t of live){
      let cap=0,best=null;for(const c of t.r.css){let v=0;for(const i of c.ix)v+=w[i];if(v>cap){cap=v;best=c}}
      ranked.push({r:t.r,cap,best});
    }
    ranked.sort((i,j)=>j.cap-i.cap);
    let bound=sums[Math.min(n,k*F)],jm=0,sum=0,j=0,quotas=x.slice();const selected=[];
    for(const z of ranked){if(j===k)break;if(!fits(z.r.b,quotas))continue;quotas=take(z.r.b,quotas);sum+=z.cap;selected.push(z);j++;
      let v=sum+sums[Math.min(n,(k-j)*F)];if(v>bound){bound=v;jm=j}}
    if(bound<total)return true;
    if(!it&&bound>1.65*total)return false;
    load.fill(0);for(let j=0;j<jm;j++)if(selected[j].best)for(const i of selected[j].best.ix)load[i]++;
    for(let i=0;i<Math.min(n,(k-jm)*F);i++)load[ordered[i]]++;
    for(const i of active){if(!load[i])w[i]=Math.min(4096,w[i]+Math.max(1,w[i]>>>2));else if(load[i]>1)w[i]=Math.max(8,Math.trunc(4*w[i]/(3+load[i])));}
  }return false;
}
 let nodes=0,cuts=0,pruned=0;const masks=Array.from({length:K+3},()=>new Uint32Array(W));
 function rec(a,n,k,x,rows,depth){
   if(++nodes>limit)throw Error('unknown');
   if(n<=k*F)return true;if(!k)return false;
   const live=[],condition=constraints(K-k);for(const r of rows){if(!fits(r.b,x)||!canUse(r,condition))continue;let cap=F;for(const c of r.css){if(c.sz<=cap)break;cap=Math.max(cap,hit(a,c))}
   if(cap>F)live.push({r,g:cap-F})}
   if(useWeights && depth<=(useWeights==='deep'?4:2) && live.length>0 && weightedCut(a,n,k,x,live)){cuts++;return false;}live.sort((a,b)=>b.g-a.g||a.r.q-b.r.q);
   for(let i=0;i<live.length;i++){
     if(bound(live,i,k,x)<n){cuts++;return false}
     const row=live[i].r,next=take(row.b,x);
     const req=Math.max(F+1,n-bound(live,i+1,k-1,next));if(req>live[i].g+F){pruned++;continue}
     let rest;const out=masks[depth];
     for(const c of row.css){
       if(c.sz<req)break;const h=hit(a,c);if(h<req)continue;
       if(!rest)rest=live.slice(i+1).map(z=>z.r);
       drop(a,out,c);touch(row,1);const works=rec(out,n-h,k-1,next,rest,depth+1);touch(row,-1);if(works)return true;
     }
   }cuts++;return false;
 }
 let k=K,x=[Math.max(0,K-3),Math.max(0,K-2),Math.max(0,K-1)],active=full,count=n,remaining=rows;
 for(const [q,choice] of prefix){const row=remaining.find(r=>r.q===q);remaining=remaining.filter(r=>r.q!==q);if(choice<0)continue;
   if(!row||choice>=row.css.length)return {feasible:false,empty_prefix:true};
   if(!fits(row.b,x)||k==0||!canUse(row,constraints(K-k)))return {feasible:false,empty_prefix:true};
   touch(row,1);const c=row.css[choice],nxt=new Uint32Array(W);count-=hit(active,c);drop(active,nxt,c);active=nxt;x=take(row.b,x);--k;
 }
 const feasible=rec(active,count,k,x,remaining,0);
 return {feasible,nodes,cuts,pruned};
};

module.exports = { generate, search };
if (require.main === module) {
    const [mode, heightArg, parityArg, budgetArg, fallbackArg, threeArg, fiveArg, method] = process.argv.slice(2);
    const height = Number(heightArg), parity = Number(parityArg);
    const budget = Number(budgetArg), fallback = Number(fallbackArg);
    if (mode === 'certify') {
        console.log(JSON.stringify(generate(height, parity, fallback, true)));
    } else if (mode === 'partition') {
        const three = Number(threeArg), five = Number(fiveArg);
        if (!Number.isInteger(budget) || budget < 3 || budget > 40 ||
            !Number.isInteger(three) || three < -1 || three > 2 ||
            !Number.isInteger(five) || five < -1 || five > 4 || !['plain','weighted','weighted-deep'].includes(method)) {
            throw Error('Invalid cardinality, partition or solver method');
        }
        const data = generate(height,parity,fallback);
        const result = search(data,budget,[157,503,2309],[[3,three],[5,five]],method==='weighted-deep'?'deep':method==='weighted');
        console.log(JSON.stringify({height,parity,budget,fallback,three,five,method,
            shifts:data.n,explicitPrimes:data.classes.length,...result}));
    } else {
        throw Error('Use certify HEIGHT PARITY BUDGET FALLBACK or partition HEIGHT PARITY BUDGET FALLBACK THREE FIVE plain|weighted|weighted-deep');
    }
}
