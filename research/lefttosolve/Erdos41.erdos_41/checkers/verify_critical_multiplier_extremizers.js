"use strict";
function check(b,m){if(!b)throw new Error(m)}
function prime(n){for(let k=2;k*k<=n;k++)if(n%k===0)return false;return n>1}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function fields(D,K,M){
 const H=4*K,L=K; let p=3*K+1;
 while(!prime(p))p++;
 let T=Math.max(3*(L+1),H+2*(L+1))+1;
 while(gcd(T,M)!==1)T++;
 const low=[];
 for(const s of D)for(const y of [-s,s]){
   const e=(L+s)%2, q=(L+y+e)/2, square=(s*s)%p, fourth=(square*square)%p;
   const U=4*(fourth+4*p*square)+e;
   low.push(T*U+M*q);
 }
 const vals=new Set(low);check(vals.size===low.length,"parameter collision");
 const sums=[],D0=new Set([0]);
 for(const s of D){D0.add(s);D0.add(-s);}
 for(let a of low)for(let b of low)sums.push(a+b);
 const expected2=new Set();for(let a of D0)for(let b of D0)expected2.add(a+b);
 const checkPart=(values,expected)=>{
   const actual=new Set();
   for(let u of values)for(let v of values){
     const d=u-v;if(d%M===0&&Math.abs(d/M)<=H)actual.add(d/M);
   }
   for(let j=-H;j<=H;j++)check(actual.has(j)===expected.has(j),"bad local discrepancy");
 };
 checkPart(low,D0);checkPart([...new Set(sums)],expected2);
 const min=Math.min(...low);return {P:low.map(x=>x-min),p,T};
}
function inspect(K,M,offset,odd=false){
 const L=Math.floor(K/2), top=Array.from({length:K-L},(_,i)=>i+L+1),T=new Set(offset.map(o=>L-o));
 const S=odd?new Set(Array.from({length:Math.ceil(K/2)},(_,i)=>2*i+1)):new Set([...T,...top.filter(x=>!T.has(x/2))]);
 const links=[];
 for(const a of S)for(const b of S)if(a<=b&&S.has(a+b))links.push([a,b,a+b]);
 check(links.length<=1,"too many links");
 const special=new Set(links.flat()),D=[...S].filter(k=>!special.has(k));const {P,p,T:guard}=fields(D,K,M);
 let A=P;
 if(links.length){
   const C=10*(Math.max(...P)+K*M+1);
   A=P.map(v=>v+C).concat([0,M*links[0][0],M*links[0][2]]);
 }
 const sums=new Set(), actual=new Set();
 for(let k=0;k<A.length;k++){
   for(let i=0;i<k;i++){const t=Math.abs(A[k]-A[i]);if(t%M===0&&t/M<=K)actual.add(t/M);}
   for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
     const v=A[i]+A[j]+A[k];check(Number.isSafeInteger(v),"loss of integer precision");
     check(!sums.has(v),"joined B3 collision");sums.add(v);
   }
 }
 check(actual.size===S.size&&[...S].every(k=>actual.has(k)),"joined spectrum mismatch");
 return {K,M,offset,odd,n:A.length,p,guard,tripleCount:sums.size,diameter:Math.max(...A)-Math.min(...A)};
}
function validateSpectra(){
 const rows=[];
 for(const K of [24,25,40,41])for(const M of [1,K,2*K+1,K*K]){
   const Ts=K%2?[[],[0]]:[[],[0],[1],[0,1]];
   for (const T of Ts) rows.push(inspect(K,M,T));
   rows.push(inspect(K,M,[],true));
 }
 return {rows:rows.length,totalTripleChecks:rows.reduce((n,r)=>n+r.tripleCount,0),
    localFourSpectrumIdentities:rows.length,localTwoSpectrumIdentities:rows.length,
    criticalStrideRows:rows.filter(r=>r.M===r.K*r.K)};
}

function optional(K,M,offset,odd=false) {
  const L=Math.floor(K/2), T=new Set(offset.map(t=>L-t));
  const S=[...(odd?new Set(Array.from({length:Math.ceil(K/2)},(_,i)=>2*i+1)):
    new Set([...T,...Array.from({length:K-L},(_,i)=>L+1+i).filter(x=>!T.has(x/2))]))].sort((a,b)=>a-b);
  const pairs=odd?[[S.at(-2),S.at(-1)]]:[[S[0],S[1]],[S.at(-2),S.at(-1)]];
  let rows=[];
  for(const [p,q] of pairs){
    const D=S.filter(s=>s!==p&&s!==q), {P}=fields(D,K,M),C=10*(Math.max(...P)+K*M+1);
    const A=P.map(v=>v+C).concat([0,M*p,M*(p+q)]);
    const seen=new Set(), links=[],degrees=new Uint16Array(A.length);
    for(let i=0;i<A.length;i++){
      for(let j=0;j<i;j++){const g=Math.abs(A[i]-A[j])/M;if(Number.isInteger(g)&&g<=K){links.push(g);degrees[i]++;degrees[j]++;}}
      for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){const x=A[i]+A[j]+A[k];check(Number.isSafeInteger(x),"integer precision");check(!seen.has(x),"duplicate triple");seen.add(x);}
    }
    check(links.length===S.length&&links.every(s=>S.includes(s)),"spectrum");
    check([...degrees].filter(n=>n===2).length===1&&[...degrees].every(n=>n>0&&n<=2),"incidence");
    rows.push({K,M,p,q,n:A.length,triples:seen.size,degreeTwo:[...degrees].filter(n=>n===2).length});
  }
  return rows;
}
function fullTable(){
 const out=[];
 for(const odd of [0,1])for(const mask of (odd?[[],[0]]:[[],[0],[1],[1,0]])) {
  const L=100,K=2*L+odd,T=mask.map(t=>L-t);
  const S=[...T,...Array.from({length:K-L},(_,i)=>i+L+1).filter(x=>!T.includes(x/2))].sort((a,b)=>a-b);
  const all=new Map();
  for(let i=0;i<S.length;i++)for(let j=i;j<S.length;j++){
   let g=S[i]+S[j]; if(!all.has(g))all.set(g,[]);all.get(g).push([S[i],S[j]]);
  }
  const pairs=[...all].filter(([_,p])=>p.length===1&&p[0][0]!==p[0][1]);
  const low=[], high=[];
  for(const [g,ps] of pairs) {
    const [a,b]=ps[0];
    if(g<3*L) low.push([a-L,b-L,S.includes(g)]);
    else high.push([a-K,b-K]);
  }
  out.push({parity:odd,mask,low,high});
 }
 return out;
}
function validateIncidences() {
 const rows=[];
 for(const K of [40,41])for(const M of [1,K*K]){
   rows.push(...optional(K,M,[],true),...optional(K,M,[],false));
   if(K%2===0) rows.push(...optional(K,M,[0],false));
 }
 return {rows,table:fullTable()};
}

function main(){return {spectra:validateSpectra(),incidences:validateIncidences()};}
const result=main();
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
