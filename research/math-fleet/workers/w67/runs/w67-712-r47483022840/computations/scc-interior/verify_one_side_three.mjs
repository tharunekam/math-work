import {readFileSync} from "node:fs";

function verifyEnhancedOneSide(packet) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const degree=[5,4,2,3],coefDen=2880;
 if(JSON.stringify(packet.degrees)!==JSON.stringify(degree)||packet.split_variable!==2||packet.coefficients_denominator!==coefDen)throw new Error("Unexpected chart specification");
 function choose(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
 const power=(x,n)=>Array.from({length:n}).reduce(a=>mul(a,x),one);
 const axis=degree.map(n=>Array.from({length:n+1},(_,j)=>{const t=rat(j,n);return Array.from({length:n+1},(_,i)=>mul(rat(choose(n,i)),mul(power(t,i),power(complement(t),n-i))));}));
 const pts=[];for(let a=0;a<=5;a++)for(let b=0;b<=4;b++)for(let c=0;c<=2;c++)for(let d=0;d<=3;d++)pts.push([a,b,c,d]);
 let checked=0,minimum=Infinity;
 for(const [halfIndex,coeffs]of [[0,packet.lower_half],[1,packet.upper_half]]){
  if(coeffs.length!==360||coeffs.some(v=>!Number.isSafeInteger(v)||v<=0))throw new Error("Nonpositive or missing chart coefficient");
  minimum=Math.min(minimum,...coeffs);
  for(const pos of pts){
   const [a,b,localC,d]=pos.map((j,i)=>rat(j,degree[i])),c=div(add(localC,rat(halfIndex)),two);
   const A=add(one,mul(two,a)),k=div(add(one,b),three),x=div(mul(two,mul(b,c)),three),y=div(mul(two,mul(complement(b),d)),three);
   const V=sub(add(add(A,one),mul(sub(A,two),k)),y),vCube=mul(square(V),V);
   const nonresource=sub(sub(add(two,mul(sub(mul(two,A),three),x)),mul(three,y)),square(k));
   const value=mul(rat(81),sub(sub(mul(rat(8),mul(k,vCube)),mul(rat(4),mul(square(A),mul(k,mul(V,nonresource))))),
     mul(rat(9),mul(square(square(A)),mul(sub(A,one),mul(x,sub(k,x)))))));
   let result=coeffs.map(BigInt).map(v=>rat(v,coefDen));
   for(let i=3;i>=0;i--){const m=degree[i]+1,weights=axis[i][pos[i]],next=[];
    for(let j=0;j<result.length;j+=m)next.push(weights.reduce((t,w,h)=>add(t,mul(w,result[j+h])),zero));result=next;
   }
   if(result.length!==1||cmp(result[0],value)!==0)throw new Error("Exact coefficient interpolation failure");
   checked++;
  }
 }
 return {status:"ONE_SIDED_EXCESS_REQUIRES_OPPOSITE_MASS_GREATER_THAN_THREE",charts:2,
  polynomial_multidegree:degree,positive_Bernstein_coefficients:720,exact_tensor_nodes_checked:checked,
  coefficient_denominator:coefDen,minimum_scaled_coefficient:minimum,global_polynomial_lower_bound:minimum/coefDen};
}

const packet=JSON.parse(readFileSync(new URL("./one-side-three-charts.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyEnhancedOneSide(packet),null,2));
