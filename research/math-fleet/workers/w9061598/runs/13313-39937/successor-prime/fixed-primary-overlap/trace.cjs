"use strict";
function fixedCharacter(dText,base,pool,tracePair,quadraticTrace){
 const d=BigInt(dText),N=(BigInt(base)**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const bound=(39937n**64n+1n)/2n+1n,mod=x=>(x%N+N)%N;let exponent=C**20n*pool.reduce((a,q)=>a*BigInt(q),1n);
 for(const z of [2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){let v=1n;while(v*z<=bound)v*=z;exponent*=v;}
 let a=N,b=mod(4n-d),u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("nonunit denominator "+a);
 const T=mod(2n*(d+4n)*u),one=tracePair(T,exponent,N),two=quadraticTrace(T,exponent,N);if(one!==two)throw Error("trace mismatch");
 return {base,discriminant:dText,exponentBits:exponent.toString(2).length,trace:String(T),residue:String(one),gcd:String(gcd(one-2n,N))};
}
module.exports={fixedCharacter};
