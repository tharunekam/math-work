"use strict";
function symbolicContext(pool){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),powers=[...new Set([1,2,3,4].flatMap(t=>Array.from({length:30},(_,i)=>t*(2*i+1))))].sort((a,b)=>a-b),M=powers.reduce((a,x)=>a*(4n**BigInt(x)*C+1n),1n);
 let E=C**63n*pool.reduce((a,x)=>a*BigInt(x),1n);for(const x of [2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){let z=1n;while(z*x<=C+1n)z*=x;E*=z;}
 return {C,M,E,full:E*M,powers};
}
function symbolicTrace(d,ctx,scalar,quad){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},inv=(x,n)=>{let a=n,b=(x%n+n)%n,u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error("denominator divisor "+a);return(u%n+n)%n;};
 const p=BigInt(d),n=ctx.C,t=2n*(p+4n)*inv(4n-p,n)%n;
 const lit=scalar(t,ctx.full,n),again=quad(t,ctx.full,n);
 if(lit!==again)throw Error("independent Lucas recurrences differ for "+d);
 const symbolResidue=n%p,isSquare=Array.from({length:d-1},(_,i)=>BigInt(i+1)**2n%p).some(q=>q===symbolResidue);
 if(symbolResidue===0n)throw Error("small factor "+d);
 return {d,requiredLegendre:isSquare?1:-1,trace:String(t),residue:String(lit),gcd:String(gcd(n,lit-2n)),exponentBits:ctx.full.toString(2).length};
}
module.exports={symbolicContext,symbolicTrace};
