"use strict";
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function factors(a){const out=[];for(let d=2;d*d<=a;++d)if(a%d===0){out.push(d);while(a%d===0)a/=d;}if(a>1)out.push(a);return out;}
function extensionField(q){
 let p=2;while(q%p)p++;let e=0,v=q;while(v%p===0){v/=p;e++;}if(v!==1)throw Error("prime power required");
 const d=3*e,N=q*q*q,M=N-1,Q=q*q+q+1,divisors=factors(M);
 const digs=(z,n)=>{let r=[];for(let i=0;i<n;i++){r.push(z%p);z=Math.floor(z/p);}return r;};
 const enc=a=>{let r=0;for(let i=a.length-1;i>=0;--i)r=p*r+a[i];return r;};
 const mod=x=>{const t=x%p;return t<0?t+p:t;};
 let f=[];
 function mul(x,y){
  const a=digs(x,d),b=digs(y,d),t=new Array(2*d-1).fill(0);
  for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];
  for(let i=2*d-2;i>=d;--i){let k=mod(t[i]);for(let j=0;j<d;j++)t[i-d+j]-=k*f[j];}
  return enc(t.slice(0,d).map(mod));
 }
 function pw(x,k){let b=1;while(k){if(k%2)b=mul(b,x);k=Math.floor(k/2);if(k)x=mul(x,x);}return b;}
 let poly=1;for(;poly<N;poly++){
  if(poly%p===0)continue;f=digs(poly,d);if(pw(p,M)!==1)continue;
  if(divisors.every(h=>pw(p,M/h)!==1))break;
 }
 if(poly===N)throw Error("primitive polynomial unavailable");
 const exp=new Int32Array(M),log=new Int32Array(N).fill(-1),line=new Int32Array(M);
 let cur=1,highPower=N/p,sh=[];for(let k=0;k<p;k++)sh.push(enc(f.map(u=>mod(-k*u))));
 function shift(z){const h=Math.floor(z/highPower),low=(z%highPower)*p;
  if(!h)return low;if(p===2)return low^sh[h];
  const a=digs(low,d),b=digs(sh[h],d);return enc(a.map((v,i)=>(v+b[i])%p));
 }
 for(let i=0;i<M;i++){if(log[cur]>=0)throw Error("primitive cycle");exp[i]=cur;log[cur]=i;cur=shift(cur);}
 if(cur!==1)throw Error("last field element");
 line[0]=-1;for(let i=1;i<M;i++){const x=exp[i],z=x%p===0?x+p-1:x-1;line[i]=log[z]%Q;}
 return {p:q,base:p,polynomial:[...f,1],M,Q,line,factorsM:divisors,g:p};
}
function directRow(A){
 const s=new Set;for(let k=0;k<A.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
   const v=A[i]+A[j]+A[k];if(s.has(v))return false;s.add(v);
 }return A.every((v,i)=>v<=(i+1)**3 && (i===0||v>A[i-1]));
}
function explore(p,want=21){
 const {base,polynomial,g,M,Q,line,factorsM}=extensionField(p);
 const ranks=new Array(want+1).fill(0);let best=[],seen=0,gens=0;
 const examples=new Map;
 for(let t=1;t<M;t++){
   if(factorsM.some(d=>t%d===0))continue;
   gens++;const roots=[];let h=0;
   for(let r=1;r<=8;r++){h+=t;if(h>=M)h-=M;const label=line[h];if(label!==0&&label!==-1&&!roots.includes(label))roots.push(label);}
   for(const label of roots){seen++;const row=[0];let f=0;
     for(let k=1;k<=Math.min(M-1,(row.length+1)**3)&&row.length<want;++k){
       f+=t;if(f>=M)f-=M;if(line[f]===label)row.push(k);
     }
     ranks[row.length]++;
     if(row.length>=7 && !examples.has(row.join(",")))examples.set(row.join(","),row);
     if(row.length>best.length){best=row;if(!directRow(best))throw Error("ordinary cross-check");}
   }
 }
 return {p,base,polynomial,generator:g,groupOrder:M,gens,seen,ranks,best,examples:[...examples.values()]};
}

function extend(B,goal,limit,initialState){
 const hi=goal**3,T=new Uint8Array(3*hi+1),P=new Uint8Array(3*hi+1), ps=[],A=[];
 function push(v) {
   for(const p of ps)T[v+p]=1;for(const a of A)T[2*v+a]=1;T[3*v]=1;
   for(const a of A){ps.push(a+v);P[a+v]=1;}ps.push(2*v);P[2*v]=1;A.push(v);
 }
 function pop(){
   const v=A.pop();for(let j=0;j<=A.length;j++)P[ps.pop()]=0;
   for(const p of ps)T[v+p]=0;for(const a of A)T[2*v+a]=0;T[3*v]=0;
 }
 function valid(x){
   if(T[3*x]||P[2*x])return false;
   for(let j=0;j<A.length;j++)if(T[2*x+A[j]]||P[x+A[j]])return false;
   for(let j=0;j<ps.length;j++)if(T[x+ps[j]])return false;
   return true;
 }
 B.forEach(push);
 let stack=initialState?initialState.stack.map(q=>({...q})): [{next:B.at(-1)+1}];
 if(initialState)initialState.tail.forEach(push);
 let best=initialState?initialState.best.slice():B.slice();
 const counts=initialState?initialState.counts.slice():Array(goal+1).fill(0);
 let nodes=0,finished=false;
 while(nodes<limit){
    if(!stack.length){finished=true;break;}
    const n=A.length,cap=Math.min((n+1)**3,hi),frame=stack.at(-1);
    let x=frame.next;while(x<=cap&&!valid(x))x++;
    if(x>cap){stack.pop();if(A.length>B.length)pop();continue;}
    frame.next=x+1;push(x);nodes++;counts[A.length]++;
    if(A.length>best.length)best=A.slice();
    if(A.length===goal){finished=true;break;}
    stack.push({next:x+1});
 }
 return {best,stack,tail:A.slice(B.length),counts,finished,nodes};
}
if(typeof module!=="undefined"&&require.main===module){
 const input=process.argv.slice(2), defaultPrimes=[4,8,9,16,25,27,32,49,64,81,121,125,128];
 const primes=input.length?input.map(Number):defaultPrimes;
 for(const p of primes){
   const r=explore(p), seeds=r.examples.filter(a=>p===11&&a.length===11);
   delete r.examples;console.log(JSON.stringify(r));
   for(const A of seeds){
     const proof=extend(A,21,1000000,null);
     if(!proof.finished||!directRow(proof.best))throw Error("extension replay");
     console.log(JSON.stringify({seed:A,best:proof.best,levels:proof.counts}));
   }
 }
}
