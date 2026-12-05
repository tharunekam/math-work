#!/usr/bin/env node
import fs from "node:fs";

function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function fib(n){if(!n)return[0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d];}
function content(d){if(d%2)return d%3===0?2n:1n;const k=d/2,[a,b]=fib(k);return k%2===0?a:2n*b-a;}
function weight(m){let c=1;if(m%2===0){c=0;while(m%2===0){m/=2;c++;}}for(let q=3;q*q<=m;q+=2)while(m%q===0){m/=q;c+=(q-1)/2;}if(m>1)c+=(m-1)/2;return c;}
function primes(n){const mask=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!mask[i]){p.push(i);if(i*i<=n)for(let j=i*i;j<=n;j+=i)mask[j]=1;}return p;}
function divisors(d){const a=[];for(let p=1;p*p<=d;p++)if(d%p===0){a.push(p);if(p*p!==d)a.push(d/p);}return a.sort((u,v)=>u-v);}
function cells(){const ds=[];for(let D=2;D<=10000;D+=2)if(weight(D/Number(gcd(BigInt(D),6n)))<=11)ds.push(D);return ds;}
function caps(x,b){let h=0;for(;x>=b;x/=b)h++;return h;}
function catalog(ds){
 const small=primes(1000000),cases={},where=new Map(),raw={};
 for(const d of ds){let G=content(d),ps=[];for(let t of small){let p=BigInt(t);if(G%p)continue;if(t!==2)ps.push(t);while(G%p===0n)G/=p;}
 cases[d]={small:ps};raw[d]=String(G);for(let h of divisors(d))if(!where.has(h))where.set(h,{d,ps});}
 const parts={};
 for(const u of [...where.keys()].sort((a,b)=>a-b)){let G=content(u);for(const t of [2,...where.get(u).ps]){const p=BigInt(t);while(G%p===0n)G/=p;}
 for(let h of divisors(u))if(h<u&&parts[h]){const part=BigInt(parts[h]);if(G%part)throw Error("primitive quotient");G/=part;}
 if(G!==1n)parts[u]=String(G);}
 for(const d of ds){const c=cases[d];c.groups=divisors(d).filter(u=>parts[u]);if(c.groups.reduce((a,t)=>a*BigInt(parts[t]),1n)!==BigInt(raw[d]))throw Error("primitive product");}
 return {cases,parts};
}
function trial(u,src){
 let R=BigInt(src),found=[],tested=0;const L=R<1000002000001n?1000000:1000000+50000*u;
 for(const [step,r] of [[u,1],[u/Number(gcd(BigInt(u),2n)),-1]]){const lo=Math.floor((1000000-r)/step)+1,hi=Math.floor((L-r)/step);let batch=[],prod=1n;
 function flush(){let reduced=R%prod;for(let a of batch){const q=BigInt(a);tested++;if(reduced%q!==0n||R%q!==0n)continue;found.push(a);while(R%q===0n)R/=q;}prod=1n;batch=[];}
 for(let k=lo;k<=hi&&R>1n;k++){let q=k*step+r;prod*=BigInt(q);batch.push(q);if(batch.length===48)flush();}if(batch.length)flush();}
 if(R>1n&&R<(BigInt(L)+1n)**2n){found.push(String(R));R=1n;}
 return {found,remaining:String(R),limit:L,quota:caps(R,BigInt(L)+1n),tested};
}
function grid(parity){const H=9000000000000000000n,F=Array.from({length:101},(_,i)=>fib(i)[0]);const vs=new Set;
 for(let s=2;s<=100;s++)for(let t=2;t<=55;t++){const o=Number(F[s]%2n+F[t]%2n),v=F[s]+F[t]**2n;if(o&&o%2!==parity&&v<=H)vs.add(v);}return [...vs];}
function gram(V,i,mod){let product=1n,chunk=1n,k=0;for(let j=0;j<i;j++){chunk*=V[i]-V[j];if(++k===28){product=product*(chunk%mod)%mod;chunk=1n;k=0;}}return product*chunk%mod;}

function blockParts(h,a,L,V,out){if(a<=1n||h%a!==0n)throw Error("basis");
 if(a<L*L){out.push({h:String(h),a:String(a),copies:1,proof:"prime-from-lower-bound"});return;}
 const R=[...new Set(V.map(v=>v%a))];let split=1n,checks=0;
 for(let i=1;i<R.length;i++){checks+=i;if(gcd(gram(R,i,a),a)>1n){for(let j=0;j<i;j++){const q=gcd(R[i]-R[j],a);if(q>1n){split=q;break;}}break;}}
 if(split===1n){out.push({h:String(h),a:String(a),copies:caps(h,L),proof:"unit-differences",representatives:R.length,checks});return;}
 if(split===a)throw Error("invalid split");let rest=h,part=1n,g=split;while(g>1n){rest/=g;part*=g;g=gcd(rest,split);}
 blockParts(part,split,L,V,out);if(rest>1n)blockParts(rest,gcd(a,rest),L,V,out);
}
function classify(periods,X,parity) {
 let V=grid(parity),r=1n;for(let i=1;i<V.length;i++)r=r*gram(V,i,X)%X;
 const D=gcd(X,r),groups={};for(let [d,row] of Object.entries(periods)){let R=BigInt(row.remaining),a=gcd(R,D),free=R,blocks=[];
 if(a>1n){let h=1n,g=a;while(g>1n){h*=g;free/=g;g=gcd(free,a);}blockParts(h,a,BigInt(row.limit)+1n,V,blocks);}
 groups[d]={wild:caps(free,BigInt(row.limit)+1n),blocks};}
 return {parity,count:V.length,pairs:V.length*(V.length-1)/2,discriminant:String(D),groups};
}
function trueMatrix(D,parity,extra,Cat,periods,partitions,opts={}){
 const c=Cat.cases[D],ps=c.small.map(String);let wild=0;for(let d of c.groups){ps.push(...periods[d].found.map(String));const r=partitions.groups[d];wild+=r.wild;for(let b of r.blocks)for(let i=0;i<b.copies;i++)ps.push(b.a);}
 const V=grid(parity);let r={period:D,parity,wildcards:wild,extra_singletons:extra,samples:V.length,column_count:ps.length};
 try{Object.assign(r,noCover(V,ps,wild+extra,opts));}catch(e){r.error=String(e);}return r;
}
function noCover(values,moduli,wild,opts={}) {
 const columns=moduli.map(s=>{let p=BigInt(s),labels=new Map,entry=new Uint16Array(values.length);for(let i=0;i<values.length;i++){let r=values[i]%p;if(!labels.has(r))labels.set(r,labels.size);entry[i]=labels.get(r);}return {entry,width:labels.size};});
 let nodes=0,cuts=0,started=Date.now();
 function solve(rows,indices,budget){
  const n=rows.length;if(++nodes>1000000||Date.now()-started>(opts.ms??120000))throw Error("limit "+nodes);if(n<=budget)return true;
  const active=[];
  for(let k of indices){const c=columns[k],h=new Uint16Array(c.width),v=new Uint16Array(n);let peak=0;
    for(let i=0;i<n;i++){const r=c.entry[rows[i]];v[i]=r;peak=Math.max(peak,++h[r]);}
    if(peak<=(opts.cap??3)){budget+=peak;if(n<=budget)return true;}else active.push({k,h,v,width:c.width,allow:new Uint8Array(c.width).fill(1),mass:new Uint32Array(c.width),peak:0});
  }
  if(!active.length){cuts++;return false;}
  let weights=new Uint16Array(n).fill(256),load=new Uint16Array(n);
  for(let round=0;round<(opts.rounds??16);round++){let total=0,cover=0;load.fill(0);const hist=new Uint16Array(4097);
    for(let w of weights){total+=w;hist[w]++;}
    if(budget){let w=4096,left=budget;while(hist[w]<left)left-=hist[w--];for(let i=0;i<n;i++)if(weights[i]>w||(weights[i]===w&&left-->0)){cover+=weights[i];load[i]++;}}
    for(let c of active){let a=c.mass;a.fill(0);for(let i=0;i<n;i++)a[c.v[i]]+=weights[i];let best=-1;for(let k=0;k<a.length;k++)if(c.allow[k]&&(best<0||a[k]>a[best]))best=k;
      if(best<0){cuts++;return false;}for(let i=0;i<n;i++)if(c.v[i]===best)load[i]++;c.peak=a[best];cover+=c.peak;}
    if(cover<total){cuts++;return false;}for(let c of active)for(let j=0;j<c.width;j++)if(cover-c.peak+c.mass[j]<total)c.allow[j]=0;
    if(round===0&&cover>2*total)break;
    for(let i=0;i<n;i++){let w=weights[i],t=load[i];if(!t)weights[i]=Math.min(4096,w+Math.max(1,w>>2));else if(t>1)weights[i]=Math.max(4,Math.floor(4*w/(3+t)));}
  }
  let best=-1,options=[],rating=-1;
  for(let j=0;j<active.length;j++){let c=active[j],o=[],single=false;for(let k=0;k<c.h.length;k++)if(c.allow[k]){if(c.h[k]>1)o.push(k);else if(c.h[k]===1)single=true;}
    if(single||!o.length)o.push(-1);let score=c.peak/Math.log2(1+o.length);if(score>rating){rating=score;best=j;options=o;}}
  const c=active[best],other=active.filter((_,j)=>j!==best).map(k=>k.k);for(let r of options){if(r===-1){if(solve(rows,other,budget+1))return true;}else{let kept=[];for(let i=0;i<n;i++)if(c.v[i]!==r)kept.push(rows[i]);if(solve(kept,other,budget))return true;}}
  return false;
 }
 const N=values.length,feasible=solve(Array.from({length:N},(_,i)=>i),columns.map((_,i)=>i),wild);return {feasible,nodes,cuts};
}
function fixedMatrix(D,p,extra,C,P,B,fixed,opts){const c=C.cases[D],qs=c.small.map(String);let wild=0;for(let u of c.groups){qs.push(...P[u].found.map(String));const b=B.groups[u];wild+=b.wild;for(let g of b.blocks)for(let i=0;i<g.copies;i++)qs.push(g.a);}const constraints=Object.entries(fixed).map(([q,r])=>[BigInt(q),BigInt(r)]);for(const [q,r] of constraints)if(!qs.includes(String(q))||r<0n||r>=q)throw Error("fixed unsupported");const remaining=qs.filter(z=>!Object.hasOwn(fixed,z)),V=grid(p).filter(v=>constraints.every(([q,r])=>v%q!==r));const r={period:D,parity:p,samples:V.length,extra_singletons:extra,wildcards:wild,fixed};try{Object.assign(r,noCover(V,remaining,wild+extra,opts));}catch(e){r.error=String(e);}return r;}

const file=process.argv[2];
if(!file)throw Error("expected the exact JSON receipt path");
const receipt=JSON.parse(fs.readFileSync(file,"utf8")),ds=cells();
const maximal=ds.filter(d=>!ds.some(e=>e>d&&e%d===0));
if(ds.length!==403||maximal.length!==88)throw Error("domain mismatch");
const extra=receipt.additional_direct_periods;
const all=[...new Set([...maximal,...extra])].sort((a,b)=>a-b);
const C=catalog(all),P={},allPeriods=Object.keys(C.parts).map(Number).sort((a,b)=>a-b);
for(let u of allPeriods)P[u]=trial(u,C.parts[u]);
const X=Object.values(P).reduce((a,g)=>a*BigInt(g.remaining),1n);
if(X.toString(2).length!==receipt.joint_bits||allPeriods.length!==receipt.primitive_periods)throw Error("factorization mismatch");
for(let p of [0,1]) {
 const B=classify(P,X,p);
 if(B.discriminant!==receipt.grid[p].discriminant||B.count!==receipt.grid[p].count)throw Error("partition mismatch");
 for(let d of all) {
    let r;
    if(d===5040){
      let nodes=4;
      for(let a=0;a<3;a++)for(let b=0;b<5;b++){
        const part=fixedMatrix(d,p,2,C,P,B,{3:a,5:b},{rounds:32,cap:1,ms:600000});
        if(part.feasible!==false)throw Error("incomplete conditional exclusion "+p+" "+d+" "+a+" "+b);
        nodes+=part.nodes;
      }
      r={feasible:false,nodes};
    }else r=trueMatrix(d,p,2,C,P,B,{rounds:20,cap:3,ms:600000});
    if(r.feasible!==false)throw Error("incomplete "+d+" "+p+" "+r.error);
    process.stdout.write(JSON.stringify({period:d,parity:p,nodes:r.nodes,feasible:false})+"\n");
 }
}
console.log("all 403 periods have at least three surviving shifts at height 9000000000000000000");
