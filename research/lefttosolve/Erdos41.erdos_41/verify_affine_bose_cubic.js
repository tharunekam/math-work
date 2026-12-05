"use strict";
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function factors(a){const out=[];for(let d=2;d*d<=a;++d)if(a%d===0){out.push(d);while(a%d===0)a/=d;}if(a>1)out.push(a);return out;}
function makeField(p){
  const M=p*p*p-1, factorsM=factors(M);
  if(factors(p).length!==1||factors(p)[0]!==p)throw Error("prime required");
  let a=0,b=1,found=false;
  for(a=0;a<p&&!found;++a)for(b=1;b<p&&!found;++b){
    let ok=true;for(let x=0;x<p;++x)if((x*x*x+a*x+b)%p===0){ok=false;break;}
    if(ok)found=true;
  }
  if(!found)throw Error("no cubic");
  --a;--b;
  function res(x){const r=x%p;return r<0?r+p:r;}
  function mul(x,y){
    const x0=x%p,x1=(x/p|0)%p,x2=x/(p*p)|0,y0=y%p,y1=(y/p|0)%p,y2=y/(p*p)|0;
    const u3=x1*y2+x2*y1,u4=x2*y2;
    return res(x0*y0-b*u3)+p*res(x0*y1+x1*y0-a*u3-b*u4)+p*p*res(x0*y2+x1*y1+x2*y0-a*u4);
  }
  function pow(x,n){let y=1;while(n){if(n%2)y=mul(y,x);n=Math.floor(n/2);x=mul(x,x);}return y;}
  let g=p;while(g<=M&&!factorsM.every(d=>pow(g,M/d)!==1))++g;
  if(g>M||pow(g,M)!==1)throw Error("primitive generator");
  const exp=new Int32Array(M),log=new Int32Array(M+1).fill(-1),line=new Int32Array(M);
  let cur=1;for(let e=0;e<M;e++){
    if(log[cur]!==-1)throw Error("period before group order");
    log[cur]=e;exp[e]=cur;cur=mul(cur,g);
  }if(cur!==1)throw Error("wrong period");
  const Q=p*p+p+1;line[0]=-1;
  for(let e=1;e<M;e++){const x=exp[e],sm=x%p===0?x+p-1:x-1;if(log[sm]<0)throw Error("field subtraction");line[e]=log[sm]%Q;}
  return {p,a,b,g,M,Q,line,factorsM};
}
function directRow(A){
 const s=new Set;for(let k=0;k<A.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
   const v=A[i]+A[j]+A[k];if(s.has(v))return false;s.add(v);
 }return A.every((v,i)=>v<=(i+1)**3 && (i===0||v>A[i-1]));
}
function explore(p,want=21){
 const {a,b,g,M,Q,line,factorsM}=makeField(p);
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
 return {p,polynomial:[a,b],generator:g,groupOrder:M,gens,seen,ranks,best,examples:[...examples.values()]};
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
 const input=process.argv.slice(2), defaultPrimes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127];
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
