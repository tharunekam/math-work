import { readFileSync } from "node:fs";

function verifyFivePricePolynomials(packet){
 function frac(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("Nonpositive denominator");let a=n<0n?-n:n,b=d;while(b){let z=a%b;a=b;b=z;}return[n/a,d/a];}
 const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>frac(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0;
 const zero=frac(0),one=frac(1),scale=(n,x)=>mul(frac(n),x),square=x=>mul(x,x),power=(x,n)=>Array(n).fill(0).reduce((a)=>mul(a,x),one),choose=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;};
 const specifications=[[5,"low"],[5,"quadratic"],[4,"quadratic"],[4,"linear"],[3,"quadratic"],[3,"linear"],[2,"quadratic"],[2,"linear"]];
 if(packet.length!==specifications.length)throw Error("Missing branch");let nodes=0,charts=0,coefficients=0,smallest=null;
 for(let v=0;v<packet.length;v++){
  const row=packet[v],[d,mode]=specifications[v],deg=mode==="low"?3:4;if(row.dimension!==d||row.branch!==mode||row.power_coefficients.length!==deg+1)throw Error("Wrong branch");
  let left=mode==="low"?zero:frac(1,d),end=mode==="low"?frac(1,5):frac(1,d-1);
  for(const ch of row.charts){const a=frac(...ch.left),b=frac(...ch.right),co=ch.coefficient_numerators.map(x=>frac(x,ch.positive_denominator));
   if(cmp(a,left)!==0||cmp(b,a)<=0||co.length!==deg+1||co.some(x=>x[0]<=0n))throw Error("Invalid coefficient chart");
   for(const x of co)if(!smallest||cmp(x,smallest)<0)smallest=x;
   for(let idx=0;idx<=deg;idx++){
    const t=frac(idx,deg),w=add(a,mul(t,sub(b,a))),r=sub(one,scale(d-1,w)),mu=mode==="low"?scale(3,square(sub(one,scale(5,w)))):zero;
    const H=mode==="low"?add(scale(6,sub(one,scale(5,w))),scale(3,w)):mode==="linear"?scale(2,w):div(scale(3,square(r)),w);
    let sum=zero;for(let j=0;j<d;j++){const q=add(H,scale(2*j,w));sum=add(sum,sub(q,div(square(q),frac(12))));}
    const g=sub(add(mu,mul(w,sum)),one),value=mode==="low"?scale(12,g):scale(12,mul(w,g));
    const polynomial=row.power_coefficients.reduce((s,c,i)=>add(s,mul(frac(c),power(w,i))),zero);
    const bernstein=co.reduce((s,c,i)=>add(s,mul(mul(frac(choose(deg,i)),c),mul(power(t,i),power(sub(one,t),deg-i)))),zero);
    if(cmp(value,polynomial)!==0||cmp(value,bernstein)!==0)throw Error("Polynomial/price mismatch");nodes++;
   }coefficients+=co.length;charts++;left=b;
  }if(cmp(left,end)!==0)throw Error("Incomplete branch interval");
 }
 return {status:"EXACT_ANALYTIC_FIVE_PRICE_REPLAY",price_branches:8,charts,positive_Bernstein_coefficients:coefficients,exact_original_expression_nodes:nodes,smallest_normalized_Bernstein_coefficient:smallest.map(String)};
}

const packet=JSON.parse(readFileSync(new URL("./five-price-polynomials.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyFivePricePolynomials(packet),null,2));
