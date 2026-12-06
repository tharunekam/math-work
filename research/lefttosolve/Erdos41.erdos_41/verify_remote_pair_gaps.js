'use strict';
// Directly compare finite remote-pair extension to the exact two exclusion sets.
function uniqueTriples(A) {
  const sums=new Set();
  for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j)for(let k=j;k<A.length;++k){
    const w=A[i]+A[j]+A[k];if(sums.has(w))return false;sums.add(w);
  }
  return true;
}
function exclusion(A){
  const gaps=new Set(),pairs=[],four=new Set();
  for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j){
    pairs.push(A[i]+A[j]);gaps.add(A[j]-A[i]);
  }
  for(const p of pairs)for(const q of pairs)four.add(p-q);
  return {gaps,four};
}
const receipt={smallRows:0,candidateTests:0,rejections:0,series:[]};
function enumerate(A){
  const {gaps,four}=exclusion(A);++receipt.smallRows;
  for(let s=1;s<=30;++s){
    const ok=!four.has(s)&&!gaps.has(2*s),b=16*(Math.max(0,...A)+s+1);
    if(uniqueTriples([...A,b,b+s])!==ok)throw Error('extension equivalence');
    receipt.candidateTests++;if(!ok)receipt.rejections++;
  }
  if(A.length>=5)return;
  for(let x=A[A.length-1]+1;x<=20;++x)if(uniqueTriples([...A,x]))enumerate([...A,x]);
}
enumerate([0]);
for(const [q,r] of [[2,1],[3,1],[4,2],[5,4]]){
  const bases=[],gaps=[],A=[0n,1n,4n];let b=4n;
  for(let s=1;s<=200;++s){
    if(s%q!==r)continue;
    const Z=exclusion(A),x=BigInt(s);
    if(Z.four.has(x)||Z.gaps.has(2n*x))continue;
    b=16n*(b+x+1n);bases.push(b);gaps.push(s);A.push(b,b+x);
    if(gaps.length===14)break;
  }
  if(!uniqueTriples(A))throw Error('constructed row failed B3');
  const X=gaps[gaps.length-1],rowGaps=exclusion(A).gaps;
  const old=Array.from({length:X},(_,i)=>i+1).filter(d=>rowGaps.has(BigInt(d)));
  if(gaps.some(s=>!old.includes(s)))throw Error('lost intended gap');
  const small=bases.filter(b=>b<=8n*BigInt(X)).length;
  const rejected=Array.from({length:X},(_,i)=>i+1).filter(s=>s%q===r&&!gaps.includes(s));
  const oldSites=2*small+3;
  if(rejected.length>oldSites**4+oldSites**2*(2+2*gaps.length))throw Error('rejection budget');
  receipt.series.push({q,r,X,targets:gaps.length,ambientGaps:old.length,
    rejected:rejected.length,smallBases:small});
}
console.log(JSON.stringify(receipt));

// Receipt: {"smallRows":565,"candidateTests":16950,"rejections":10363,"series":[{"q":2,"r":1,"X":59,"targets":14,"ambientGaps":17,"rejected":16,"smallBases":1},{"q":3,"r":1,"X":88,"targets":14,"ambientGaps":17,"rejected":16,"smallBases":1},{"q":4,"r":2,"X":114,"targets":14,"ambientGaps":17,"rejected":15,"smallBases":1},{"q":5,"r":4,"X":74,"targets":14,"ambientGaps":17,"rejected":1,"smallBases":1}]}
