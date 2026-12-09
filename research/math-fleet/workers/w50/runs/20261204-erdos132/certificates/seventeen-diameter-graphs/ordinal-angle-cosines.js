'use strict';

// A side of rank i is the sum of the first i strictly positive length gaps.
// Expanding cos(A)-cos(B) after clearing the two positive denominators
// yields six products of four such sums. Equal-sign coefficients certify its sign.
const products = new Map(), signatures = new Map(), index = new Map();
let monomials=0;
for(let i=1;i<=8;i++)for(let j=i;j<=8;j++)for(let k=j;k<=8;k++)for(let l=k;l<=8;l++)
  index.set(((i*9+j)*9+k)*9+l,monomials++);
function product(ranks) {
  const sorted=ranks.slice().sort((u,v)=>u-v);
  const key=sorted.reduce((a,b)=>9*a+b,0);
  if(!products.has(key)){
    const co=new Uint8Array(monomials);
    for(let i=1;i<=sorted[0];i++)for(let j=1;j<=sorted[1];j++)
      for(let k=1;k<=sorted[2];k++)for(let l=1;l<=sorted[3];l++){
        const h=[i,j,k,l].sort((u,v)=>u-v).reduce((a,b)=>9*a+b,0);
        co[index.get(h)]++;
      }
    products.set(key,co);
  }
  return products.get(key);
}
function decode(key){return [Math.floor(key/81),Math.floor(key/9)%9,key%9];}
// Compare cos(A) with cos(B), or with -cos(B) for a supplemented second angle.
// Returns 1, -1, 0 or null if coefficient signs do not give a verdict.
function cosineSign(left,right,supplement=false){
  const cacheKey=(left*729+right)*2+Number(supplement);
  if(signatures.has(cacheKey))return signatures.get(cacheKey);
  const [a,b,c]=decode(left),[d,e,f]=decode(right);
  const terms=[[a,a,d,e],[b,b,d,e],[c,c,d,e],[d,d,a,b],[e,e,a,b],[f,f,a,b]].map(product);
  const s=supplement?1:-1;
  let positive=false,negative=false;
  for(let i=0;i<monomials;i++){
    const u=terms[0][i]+terms[1][i]-terms[2][i]+s*(terms[3][i]+terms[4][i]-terms[5][i]);
    if(u>0)positive=true;
    if(u<0)negative=true;
    if(positive&&negative)break;
  }
  const answer=positive&&negative?null:positive?1:negative?-1:0;
  signatures.set(cacheKey,answer);
  return answer;
}
module.exports={cosineSign};
