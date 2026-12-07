import {readFileSync} from "node:fs";

function verifyOneSide(coeff) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const degrees=[3,2,2,2],scale=24,positions=[];
 for(let a=0;a<=3;a++)for(let b=0;b<=2;b++)for(let c=0;c<=2;c++)for(let d=0;d<=2;d++)positions.push([a,b,c,d]);
 if(coeff.length!==108||coeff.some(v=>!Number.isSafeInteger(v)||v<=0))throw new Error("Invalid Bernstein array");
 const choose=(n,k)=>k<0||k>n?0:n===3&&k>0&&k<3?3:n===2&&k===1?2:1;
 const power=(v,n)=>Array.from({length:n}).reduce(x=>mul(x,v),one);
 const basis=(x,n,i)=>mul(rat(choose(n,i)),mul(power(x,i),power(complement(x),n-i)));
 let tests=0;
 for(const pos of positions){
  const input=pos.map((v,i)=>rat(v,degrees[i])),[a,b,c,d]=input,A=add(one,a),K=add(one,b);
  const Y=mul(two,mul(complement(b),c)),S=mul(mul(a,K),d),V=add(sub(sub(add(mul(A,add(three,K)),three),mul(two,K)),Y),S);
  const direct=add(mul(two,square(V)),mul(square(A),sub(add(sub(sub(square(K),mul(six,K)),rat(12)),mul(rat(9),Y)),mul(rat(18),S))));
  let interpolated=zero;
  for(let j=0;j<positions.length;j++){
   const term=positions[j].reduce((v,r,i)=>mul(v,basis(input[i],degrees[i],r)),rat(coeff[j],scale));
   interpolated=add(interpolated,term);
  }
  if(cmp(direct,interpolated)!==0)throw new Error("Exact grid mismatch at "+pos.join(","));
  tests++;
 }
 return {status:"ALL_UNCAPPED_VERTICES_ON_ONE_SIDE_EXCLUDED_WHEN_OPPOSITE_MASS_AT_MOST_TWO",
  polynomial_multidegree:degrees,all_exact_tensor_grid_nodes:tests,positive_coefficients:coeff.length,
  coefficient_denominator:scale,minimum_scaled_coefficient:Math.min(...coeff),maximum_scaled_coefficient:Math.max(...coeff),
  minimum_polynomial_lower_bound:Math.min(...coeff)/scale};
}

const weights=JSON.parse(readFileSync(new URL("./one-side-bernstein.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyOneSide(weights),null,2));
