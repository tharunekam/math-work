function verifyLaguerre(){
 function fac(x){let y=1n;for(let i=2;i<=x;i++)y*=BigInt(i);return y}
 function C(n,k){return k<0||k>n?0n:fac(n)/(fac(k)*fac(n-k))}
 function sign(k){return k%2?-1n:1n}
 let scalarProducts=0, multiplicationEntries=0, separatedLayers=0;
 for(let s=1;s<=9;s++){
  for(let i=0;i<=s;i++)for(let j=0;j<=s;j++){
   const den=fac(s)**2n;let inner=0n,mult=0n;
   for(let a=0;a<=i;a++)for(let b=0;b<=j;b++){
    const w=sign(i+j+a+b)*C(i,a)*C(j,b)*den/(fac(a)*fac(b));
    inner+=w*fac(a+b);mult+=w*fac(a+b+1)
   }
   if(inner!==(i===j?den:0n))throw Error("Laguerre norm");
   const ref=i===j?2*i+1:(Math.abs(i-j)===1?Math.max(i,j):0);
   if(mult!==den*BigInt(ref))throw Error("Jacobi entry");
   scalarProducts++;multiplicationEntries++;
  }
  let t=Array.from({length:s+2},(_,i)=>i===s+1?0n:BigInt((i*5+3)%11));
  const a=t.slice(0,-1).reduce((u,v,i)=>u+BigInt(2*i+1)*v*v+(i?2n*BigInt(i)*v*t[i-1]:0n),0n);
  let b=0n;for(let j=1;j<=s+1;j++)b+=BigInt(j)*(t[j-1]+t[j])**2n;
  if(a!==b)throw Error("layer convention");separatedLayers++;
 }
 return {laguerre_inner_products:scalarProducts,exact_multiplication_entries:multiplicationEntries,
    layer_factorizations:separatedLayers};
}

console.log(JSON.stringify(verifyLaguerre(),null,2));
