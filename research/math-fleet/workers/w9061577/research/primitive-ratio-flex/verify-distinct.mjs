#!/usr/bin/env node
const slopes=[[1,5],[5,11],[7,11],[5,13],[11,13],[1,17],[15,17],[11,21],
 [7,25],[11,25],[3,29],[7,29],[25,29],[5,31],[17,31]];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
const N=210768n;
const rows=slopes.map(([u,v])=>{
 const U=BigInt(u),V=BigInt(v),A=U**3n+V**3n,B=U+V;
 const numerator=-110592n*A*B**3n;
 const denominator=(4n*A-4n*B**3n-27n*A*N*N)**2n-432n*A*B**3n*N*N;
 const content=gcd(numerator,denominator);
 if(denominator<=0n)throw Error("singular or unexpected sign");
 return {u,v,B:String(B),jNumerator:String(numerator/content),jDenominator:String(denominator/content)};
});
const product=rows.reduce((a,r)=>a*BigInt(r.jDenominator),1n);
for(const row of rows){
 const d=BigInt(row.jDenominator),others=product/d;let privatePart=d;
 for(;;){const g=gcd(privatePart,others);if(g===1n)break;privatePart/=g;}
 if(privatePart<=1n||d%privatePart!==0n||gcd(privatePart,others)!==1n)throw Error("private factor failed");
 row.privateDivisor=String(privatePart);
}
console.log(JSON.stringify({slopes:rows.length,geometricallySeparatedPairs:rows.length*(rows.length-1)/2,rows},null,2));
