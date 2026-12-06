"use strict";
function check(x,m){if(!x)throw Error(m);}
function val2(x){if(x<0n)x=-x;check(x!==0n,"nonzero valuation");return (x&-x).toString(2).length-1;}
function prod(start,n){let p=1n;for(let j=0;j<n;++j)p*=BigInt(start+j);return p;}
function sum(s){return s.reduce((a,b)=>a+b,0);}
function W(d,s){
  let row=Array(s.length+1).fill(1n);
  for(const e of s){const w=1n<<BigInt(e);
    row=row.slice(0,-1).map((v,k)=>v+BigInt(d+k)*w*row[k+1]);}
  return row[0];
}
function complete(A,B) {
  const a=A.length,b=B.length,g=Math.abs(a-b-2),p0=Math.min(a,b+2),D=sum(A)-sum(B);
  if(a%2!==b%2||!g)return {solution:null,steps:0};
  const cap=a<b+2?D+2:-D;
  if(cap<=0)return {solution:null,steps:0};
  const maxProd=1n<<BigInt(cap), reserved=new Set([...A,...B]),H=[];
  let last=0,steps=0;
  while(prod(H.length+p0+1,g)<maxProd){
    const error=W(1,[...A,...H])-W(3,[...B,...H]); ++steps;
    if(!error)return {solution:(H.length+a)%2?H:null,steps};
    const next=val2(error)-1;
    if(next<=last||reserved.has(next))break;
    last=next;H.push(next);
  }
  return {solution:null,steps};
}
function bits(mask,k,R){const s=[];for(let i=0;i<k;++i)if((mask>>i)&1)s.push(R+i);return s;}
function main(){
  const signatures={cores:0,totalSteps:0,maxSteps:0,hits:0};
  for(let code=1;code<3**9;++code){
    const A=[],B=[];
    for(let e=2,n=code;e<=10;++e,n=Math.floor(n/3)){
      if(n%3===1)A.push(e);if(n%3===2)B.push(e);}
    const r=complete(A,B);++signatures.cores;signatures.totalSteps+=r.steps;
    signatures.maxSteps=Math.max(signatures.maxSteps,r.steps);
    if(r.solution)++signatures.hits;
  }
  check(signatures.hits===0,"completion replay");
  const signed={checks:0};
  for (const [A,B,H] of [[[3,11],[7],[1,2,6,17]],[[2,8],[3,10],[1,4,5,12]],[[4],[12],[1,2,7,11]],[[1,13],[6],[2,3,9,14]]]){
    const errors=Array.from({length:1<<H.length},(_,i)=>{
      const s=H.filter((_,j)=>(i>>j)&1);
      return W(1,[...A,...s])-W(3,[...B,...s]);
    });
    for(let i=0;i<errors.length;++i)for(let j=0;j<i;++j){
      const e=H[val2(BigInt(i^j))];
      check(val2(errors[i]-errors[j])===e+1,"signed isometry");++signed.checks;
    }
  }
  const k=10,N=1<<k,R=2,mod=1<<(R+k+2),w1=[],w3=[];
  for(let t=0;t<N;++t){const s=bits(t,k,R);w1.push(Number(W(1,s)%BigInt(mod)));w3.push(Number(W(3,s)%BigInt(mod)));}
  const worstByRuns={};
  for(let E=0;E<N;++E){
    let runs=0;for(let j=0;j<k;++j)if(((E>>j)&1)&&(!j||!((E>>(j-1))&1)))++runs;
    const counts=new Uint16Array(mod);
    let peak=0;for(let t=0;t<N;++t){const y=(w1[t^E]-w3[t])&(mod-1);peak=Math.max(peak,++counts[y]);}
    check(peak<=2**runs,"unsigned fiber bound");
    worstByRuns[runs]=Math.max(worstByRuns[runs]||0,peak);
  }
  return {signedIsometry:signed,deterministicCompletions:signatures,unsignedPatterns:N,
    unsignedInputsPerPattern:N,unsignedModulus:mod,largestObservedFiberByRuns:worstByRuns};
}
if(!module.parent)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
