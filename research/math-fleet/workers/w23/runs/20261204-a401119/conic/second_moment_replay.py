"use strict";
function bitDegree(a){return 31-Math.clz32(a);}
function polyRem(a,b){while(a && bitDegree(a)>=bitDegree(b))a^=b<<(bitDegree(a)-bitDegree(b));return a;}
function polyGcd(a,b){while(b){const r=polyRem(a,b);a=b;b=r;}return a;}
function mul(a,b,p){const top=1<<bitDegree(p);let v=0;while(b){if(b&1)v^=a;b>>>=1;a<<=1;if(a&top)a^=p;}return v;}
function pow(a,e,p){let v=1;while(e){if(e&1)v=mul(v,a,p);a=mul(a,a,p);e>>>=1;}return v;}
function isIrreducible(p){const n=bitDegree(p);let x=2;for(let i=1;i<=n;i++){x=mul(x,x,p);if(i<=Math.floor(n/2)&&polyGcd(x^2,p)!==1)return false;}return x===2;}
function go(m){
 const n=2*m,Q=1<<n,q=1<<m;let p=(1<<n)|1;while(!isIrreducible(p))p+=2;
 const D=new Uint32Array(Q),traces=new Map();
 for(let x=0;x<Q;x++){const t=x^pow(x,q,p),b=pow(x,q+9,p)^pow(x^1,q+9,p);
   D[b]++;if(!traces.has(t))traces.set(t,new Map());const row=traces.get(t);row.set(b,(row.get(b)||0)+1);}
 const hist={},counts={};let M=0;
 for(const row of traces.values()){const H=q/row.size;if(![2,4,8].includes(H)||[...row.values()].some(v=>v!==H))throw Error("slice");
   hist[H]=(hist[H]||0)+1;}
 for(const v of D){M+=v*v;counts[v]=(counts[v]||0)+1;}
 if(traces.size!==q||M!==4*q*q-(m%2===0?6*q:0))throw Error("moment");
 const A=[];for(const [t,row] of traces){const b=row.keys().next().value,r=b^pow(b,q,p);if(r!==mul(t^1,pow(t,8,p),p))throw Error("relative trace");A.push([t,r,row]);}
 let pairs=0,ordinary=0,exceptional=0;
 for(const [t,r,f] of A)for(const [s,w,g] of A)if(s!==t&&r===w){let N=0;for(const [v,k] of f)N+=k*(g.get(v)||0);pairs++;
   if((t===0&&s===1)||(t===1&&s===0)){if(N!==(m%2===1?2*q:0))throw Error("exception");exceptional+=N;}
   else {if(N!==q)throw Error("transversal");ordinary+=N;}}
 if(pairs!==q-(m%2===0?2:0))throw Error("trace-pair count");
 return {m,q,model:p,sliceHistogram:hist,orderedEqualTracePairs:pairs,crossOrdinary:ordinary,crossExceptional:exceptional,fullMoment:M,fullDerivativeHistogram:counts};
}
for(const m of [1,2,4,5,7,8])console.log(JSON.stringify(go(m)));
