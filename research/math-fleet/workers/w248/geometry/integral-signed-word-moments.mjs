function infiniteSignedMoments(cap){
 const M=new Array(cap+1).fill(0n),N=new Array(cap+1).fill(0n),P=new Array(cap+1).fill(0n);
 function push(h,sq,count,words){if(h<=cap){M[h]+=sq;P[h]+=count;N[h]+=words;}}
 push(0,1n,1n,1n);push(1,2n,2n,2n);push(2,4n,1n,2n);
 for(let k=1;k<=cap;k++){const imp=BigInt(2*k+2);push(k,2n,2n,2n);push(k+2,2n*imp**2n,2n,2n*imp);
  push(k+1,8n,8n,8n);const v=k===1?3n:2n;push(k+2,4n*v*v,4n,4n*v);}
 const buckets=Array.from({length:cap+1},()=>new Map());
 function put(z){const {x,y,last,types}=z,h=Math.min(x,y);if(h>cap)return;const key=[x,y,last,types].join(","),old=buckets[h].get(key);
  if(!old){buckets[h].set(key,z);return;}for(const k of ["a","b","aa","ab","bb","ct"])old[k]+=z[k];}
 for(const l of [0,1]){const a=l?2n:1n,b=l?1n:2n;put({x:l,y:1-l,last:0,types:0,a,b,aa:a*a,ab:a*b,bb:b*b,ct:1n});}
 for(let h=0;h<=cap;h++)for(const z of buckets[h].values()){
  const {x,y,last,types,a,b,aa,ab,bb,ct}=z;if(types===3){push(x,aa/2n,2n*ct,a);push(y,bb/2n,2n*ct,b);}
  for(const t of [1,2])if(last!==t)for(let k=1;k+h<=cap;k++){
   if(t===1){const j=k===1&&y<x?1n:0n;put({x:x+k,y:x+k+1,last:t,types:types|t,a,b:2n*(a+j*b),aa,ab:2n*(aa+j*ab),bb:4n*(aa+j*(2n*ab+bb)),ct});}
   else{const j=k===1&&x<y?1n:0n;put({x:y+k+1,y:y+k,last:t,types:types|t,a:2n*(b+j*a),b,aa:4n*(bb+j*(2n*ab+aa)),ab:2n*(bb+j*ab),bb,ct});}
  }
 }return {population:P.map(String),geodesicStrings:N.map(String),secondMoment:M.map(String)};
}
function exactSignedMomentFraction(){
 const trim=a=>{let k=a.length;while(k>1&&a[k-1]===0n)k--;return a.slice(0,k);};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
 const mul=(a,b)=>{const o=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]+=a[i]*b[j];return trim(o);};
 const rat=(a,b=[1n])=>[trim(a),trim(b)], c=v=>rat([BigInt(v)]), plus=(a,b)=>rat(add(mul(a[0],b[1]),mul(a[1],b[0])),mul(a[1],b[1])), prod=(a,b)=>rat(mul(a[0],b[0]),mul(a[1],b[1])), neg=a=>[a[0].map(x=>-x),a[1]], minus=(a,b)=>plus(a,neg(b)), div=(a,b)=>rat(mul(a[0],b[1]),mul(a[1],b[0])), sum=a=>a.reduce(plus,c(0)),scale=(k,a)=>prod(c(k),a);
 const z=rat([0n,1n]),t=prod(z,z),z3=prod(z,t),f=minus(c(1),z),s=div(t,f);
 const U=scale(2,plus(div(z,f),scale(4,s)));
 const V=scale(2,sum([scale(2,div(z,f)),scale(8,s),scale(4,t)]));
 const W=scale(2,sum([scale(4,div(z,f)),scale(16,s),scale(20,t)]));
 const first=[U,V,W];
 const L=[[c(0),c(0),s],[c(0),scale(2,t),scale(2,s)],[scale(4,t),scale(8,t),scale(4,s)]];
 const E=L.map((row,i)=>row.map((v,j)=>minus(c(i===j?1:0),v)));
 const b=L.map(row=>sum(row.map((v,j)=>prod(v,first[j]))));
 const det=A=>sum([[1,0,1,2],[1,1,2,0],[1,2,0,1],[-1,0,2,1],[-1,2,1,0],[-1,1,0,2]].map(([sg,i,j,k])=>scale(sg,prod(A[0][i],prod(A[1][j],A[2][k])))));
 const e=det(E),sol=i=>div(det(E.map((row,j)=>row.map((v,k)=>k===i?b[j]:v))),e);
 const interior=div(plus(sol(0),prod(z,sol(2))),c(2));
 const kplus=minus(div(plus(c(1),z),prod(f,prod(f,f))),c(1));
 const boundary=sum([c(1),scale(2,z),scale(4,t),scale(2,div(z,f)),scale(8,prod(t,kplus)),scale(8,div(t,f)),scale(16,div(z3,f)),scale(20,z3)]);
 const total=plus(interior,boundary);
 const P=[1,0,-2,42,-121,-18,2,-256,200,72,-80,32].map(BigInt),D=[1,-1,-6,2,-12,0,8].map(BigInt),Q=mul(mul(f[0],mul(f[0],f[0])),D);
 if(trim(add(mul(total[0],Q),mul(total[1],P).map(v=>-v))).some(v=>v!==0n))throw Error("symbolic rational-function identity failed");
 return {numerator:P.map(String),denominator:Q.map(String)};
}
function signedMomentBFS(R){const pts=[[1,0,0,1]],key=A=>A.join(","),seen=new Map([[key(pts[0]),[0,1n]]]),population=[],geodesicStrings=[],secondMoment=[];const side=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]];for(let i=0;i<pts.length;i++){const A=pts[i],[h,w]=seen.get(key(A));if(h===R)continue;for(const v of side(A)){const id=key(v);if(!seen.has(id)){seen.set(id,[h+1,0n]);pts.push(v);}const p=seen.get(id);if(p[0]===h+1)p[1]+=w;}}for(const [h,w] of seen.values()){population[h]=(population[h]??0n)+1n;geodesicStrings[h]=(geodesicStrings[h]??0n)+w;secondMoment[h]=(secondMoment[h]??0n)+w*w;}return {population:population.map(String),geodesicStrings:geodesicStrings.map(String),secondMoment:secondMoment.map(String)};}
import {readFileSync} from "node:fs";
import {integralSignedWordCounts} from "./signed-integral-word-counts.mjs";
const reports=JSON.parse(readFileSync(new URL("./borel-census/signed-first-fold-second-moments.json",import.meta.url),"utf8"));
const small=signedMomentBFS(16), data=infiniteSignedMoments(100), frac=exactSignedMomentFraction();
for(const [k,seq] of Object.entries(small)) for(let h=0;h<seq.length;h++) if(seq[h]!==data[k][h]) throw Error("signed integral BFS disagrees");
for(let d=0;d<=100;d++){let v=0n;for(let j=0;j<frac.denominator.length&&j<=d;j++)v+=BigInt(frac.denominator[j])*BigInt(data.secondMoment[d-j]);if(v!==BigInt(frac.numerator[d]??0))throw Error("moment recurrence error");}
for(const {n,r,integralSignedSecondMoment,basedSignedRelatorStrings,finiteSignedSecondMoment} of reports){if(data.secondMoment[r]!==integralSignedSecondMoment||BigInt(integralSignedSecondMoment)+BigInt(basedSignedRelatorStrings)!==BigInt(finiteSignedSecondMoment))throw Error("dyadic first fold");}
const checks=[[[1,3,0,1],3,1n],[[-1,-3,0,-1],5,8n],[[1,0,1,1],3,3n]];
for(const [A,h,s] of checks){const w=integralSignedWordCounts(A);if(w.h!==h||w.signed!==s)throw Error("integral signed count export");}
console.log(JSON.stringify({fraction:frac,dyadic:reports},null,2));
