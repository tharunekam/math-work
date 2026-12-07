"use strict";
function threeLayerMillion() {
 const limit=1000000,cap=(1n<<1000001n)-1n,domain=cap^3n;
 const primes=[2,3,5,7,11,13,17,19,23];
 function phi(x){let left=x,val=1;for(const p of primes){if(left%p)continue;let pk=1;while(left%p===0){left/=p;pk*=p}val*=pk/p*(p-1)}return left===1?val:val*(left-1)}
 const gcd=(x,y)=>{while(y){let t=x%y;x=y;y=t}return x};
 for(let y=1;y<=827;y++){let cop=0;for(let j=0;j<y;j++)if(gcd(y,j)===1)cop++;if(phi(y)!==cop)throw Error("Trial division discrepancy at "+y)}
 function layer(p1,p2,n,f){let a1=0n,a2=0n;for(let k=n-1;k>=0;k--){const g=f(k);if(g>limit)continue;const d=BigInt(g),s1=(p1<<d)&cap,s2=(p2<<d)&cap;a2|=s2|(a1&s1);a1|=s1}return [a1,a2]}
 const a=layer(1n,0n,32,x=>x**4),b=layer(...a,1413,j=>(j+1)*(j+2)/2),c=layer(...b,827,j=>(j+1)*phi(j+1));
 const exc=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];let E=0n;for(const n of exc)E|=1n<<BigInt(n);
 if((c[0]&domain)!==domain||((c[1]|E)&domain)!==domain)throw Error("Registered simultaneous mask equality failed");
 if((c[1]&E)!==0n)throw Error("Unexpected double in restricted row family");
 function pop(x){const lut=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];let result=0;for(const h of x.toString(16))result+=lut[parseInt(h,16)];return result}
 return {replayed:"A262982 million-case adaptation of Qwer2077 canonical layer semantics",
  cap_bits:1000001,dimensions:[32,1413,827],stage_counts:[a,b,c].map(p=>p.map(pop)),
  distinct_positive_covered:pop(c[0]&domain),distinct_double_covered:pop(c[1]&domain),exception_count:exc.length,
  remaining_witness_gaps:0,remaining_duplicate_gaps_outside_exceptions:0,totients_independently_recomputed:827};
}
console.log(JSON.stringify(threeLayerMillion(),null,2));
