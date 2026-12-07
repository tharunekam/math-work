'use strict';
const mod=(v,p)=>((v%p)+p)%p;
const prime=p=>p>=2&&!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,n)=>n+2).some(a=>p%a===0);
function must(check,msg){if(!check)throw Error(msg);}
function plus(A,B,p,sign=1){const R=new Set();for(const x of A)for(const y of B)R.add(mod(x+sign*y,p));return R;}
const quad=(S,p)=>{const T=plus(S,S,p,-1);return plus(T,T,p);};
function commonMissing(D,E,p){let n=0;for(let q=1;q<p;q++)if(!D.has(q)&&!E.has(q))n++;return n;}
function tripleLaw(p,r,m){
  const graph=new Map();
  for(let j=0;j<=m;j++)for(let i=0;i+j<=m;i++){
    const x=mod(i+r*j,p);
    if(graph.has(x)&&graph.get(x)!==j%p)return false;
    graph.set(x,j%p);
  }
  return true;
}
let triples=0,nonlinear=0,pairings=0,minMissing=null,bestPair=null;
for(let p=3;p<=499;p+=2){
  if(!prime(p))continue;
  const bad=[];
  for(let r=2;r<p;r++){
    triples++;
    if(!tripleLaw(p,r,12))continue;
    nonlinear++;
    const S=new Set([0,1,r]), D=quad(S,p), DD=quad(plus(S,S,p,-1),p), twice=plus(D,D,p);
    must([...twice].every(x=>DD.has(x)),'lift');
    must(3*DD.size<=2*p+1,'eight');
    must(3*D.size<=p+2,'four');
    bad.push([r,D]);
  }
  for(let i=0;i<bad.length;i+=Math.max(1,Math.ceil(bad.length/16))){
    const [r,D]=bad[i];
    for(let j=0;j<bad.length;j+=Math.max(1,Math.ceil(bad.length/16))){
      const [s,E]=bad[j], m=commonMissing(D,E,p);pairings++;
      must(3*m>=p-1,'simultaneously missing');
      if(!bestPair||m*bestPair[1]<bestPair[0]*(p-1)){
        bestPair=[m,p-1];minMissing={p,r,s,count:m,nonzero:p-1};
      }
    }
  }
}
const p=2017, A=5,B=4,D=53, samples=[];
must(prime(p)&&12*(A-1)<D&&12*((A-1)+D*(B-1))<p,'digit hypotheses');
const domain=[];
for(let a=0;a<A;a++)for(let b=0;b<B;b++)domain.push([a+D*b,b]);
let graph=new Map([[0,0]]);
for(let ell=1;ell<=12;ell++){
  const next=new Map();
  for(const [x,y] of graph)for(const [a,b] of domain){
    const t=mod(x+a,p),w=mod(y+b,p);
    must(!next.has(t)||next.get(t)===w,'genuine twelve-term law');next.set(t,w);
  }
  graph=next;
}
const S=new Set(domain.map(x=>x[0])),bigD=quad(S,p),bigDD=quad(plus(S,S,p,-1),p);
must(3*bigD.size<=p+2&&3*bigDD.size<=2*p+1,'nonaffine digit caps');
const M=new Array(p).fill(0);
for(let t=0;t<43;t++){
  const x=1+mod(97*t+18*t*t,p-1),y=1+mod(71*t+24*t*t,p-1);
  const E=new Set([...bigD].map(a=>mod(a*x,p))),F=new Set([...bigD].map(a=>mod(a*y,p)));
  const n=commonMissing(E,F,p);must(3*n>=p-1,'paired');
  for(let q=1;q<p;q++)if(!E.has(q)&&!F.has(q))M[q]++;
  samples.push(n);
}
const best=Math.max(...M),q=M.indexOf(best);
must(3*best>=43&&q>0,'global same step');
const report={exhaustive_normalized_three_point_domains:{maxPrime:499,examined:triples,nonaffineOrderTwelve:nonlinear,sampledPairs:pairings,leastSampledCommonMissing:minMissing},independently_rotated_two_digit_fibers:{p,A,B,radix:D,card:S.size,twelveSumGraph:graph.size,quadDomain:bigD.size,eightDifferenceDomain:bigDD.size,pairedContexts:43,minimumCommonMissing:Math.min(...samples),maximumCommonMissing:Math.max(...samples),winningSingleIncrement:q,contextsWithWinningIncrement:best}};
console.log(JSON.stringify(report,null,2));
