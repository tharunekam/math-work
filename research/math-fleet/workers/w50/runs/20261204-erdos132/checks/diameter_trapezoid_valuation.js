function replay(){
 let forms=0,tri=0,detChecks=0,traceChecks=0;
 const v2=(n)=>{if(n===0n)throw Error("zero");if(n<0n)n=-n;let v=0;while(n%2n===0n){n/=2n;v++;}return v;};
 const p=[];
 for(let a=1;a<=14;a++)for(let b=0;b<a;b++)if((a+b)%2===1){
  const B=2n**BigInt(b),C=2n**BigInt(a-b);
  const num=2n*B*B*C*C-C*C-1n, den=2n*C*(B*B*C+1n);
  if(num%2n!==1n||v2(num)-v2(den)!==-(a-b)-1)throw Error("dot valuation");
  const A=B*C;
  if(num*(2n*A*B*(A*B+1n))!==(2n*A*A*B*B-A*A-B*B)*den)throw Error("fraction identity");
  const k=a+b;
  if((2n**BigInt(k)+1n)%3n!==0n)throw Error("grade");
  p.push({num,den,val:v2(num)-v2(den)});forms++;
 }
 for(const a of p)for(const b of p)for(const c of p){
  const vals=[0,1+a.val+b.val+c.val,2*a.val,2*b.val,2*c.val];
  const mn=Math.min(...vals);if(vals.filter(x=>x===mn).length!==1)throw Error("nonunique lowest");
  tri++;
  // Clear positive common denominator in 1 + 2xyz - x²-y²-z².
  const a2=a.den*a.den,b2=b.den*b.den,c2=c.den*c.den;
  const t=a2*b2*c2-a.num*a.num*b2*c2-b.num*b.num*a2*c2-c.num*c.num*a2*b2;
  const u=2n*a.num*b.num*c.num*a.den*b.den*c.den;
  if(t+u===0n||t-u===0n)throw Error("zero Gram");
  detChecks+=2;
 }
 for(let p=1n;p<=16n;p++)for(let q=1n;q<=16n;q++)for(let h=1n;h<=16n;h++){
  const l4=4n*h*h+(p-q)**2n,d4=4n*h*h+(p+q)**2n,g4=4n*h*h-(p+q)**2n;
  if(d4-l4!==4n*p*q||g4!==l4-2n*(p*p+q*q))throw Error("trapezoid");
  traceChecks++;
 }
 return {scope:"exact dyadic valuations, cleared rational Gram determinants, trapezoid identities; not a Lean receipt",odd_exponent_pairs:forms,valuation_triples:tri,exact_signed_gram_determinants:detChecks,trapezoid_identity_checks:traceChecks,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
