"use strict";
function towerNorm(base,d,pool,mode="window"){
 const B=BigInt(base),N=(B**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),bound=(39937n**64n+1n)/2n+1n;
 let E=C**20n*pool.reduce((a,q)=>a*BigInt(q),1n);for(const p of [2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){let v=1n;while(v*p<=bound)v*=p;E*=v;}
 const norm=x=>(x%N+N)%N,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},id=n=>[1n,...Array(n-1).fill(0n)];
 function mul(a,b,square=false){const n=a.length,r=Array(2*n-1).fill(0n);if(square){for(let i=0;i<n;i++){r[2*i]+=a[i]*a[i];for(let j=0;j<i;j++)r[i+j]+=2n*a[i]*a[j]}}else{for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(b[j]!==0n)r[i+j]+=a[i]*b[j];}for(let k=n;k<2*n-1;k++)r[k-n]+=B*r[k];return r.slice(0,n).map(x=>x%N);}
 const sz=2*d,x=id(sz);x[0]=2n;x[1]=1n;let y=id(sz);
 if(mode==="window"){const powers=[id(sz),x];for(let j=2;j<16;j++)powers.push(mul(powers[j-1],x));for(const s of E.toString(16)){for(let i=0;i<4;i++)y=mul(y,y,true);const digit=parseInt(s,16);if(digit)y=mul(y,powers[digit]);}}
 else if(mode==="binary"){for(const c of E.toString(2)){y=mul(y,y,true);if(c==='1'){const a=[norm(2n*y[0]+B*y[sz-1])];for(let i=1;i<sz;i++)a.push(norm(2n*y[i]+y[i-1]));y=a;}}}else throw Error("unknown power method");
 const odd=Array.from({length:d},(_,j)=>y[2*j+1]);
 let poly=odd;while(poly.length>1){const n=poly.length/2,e=[],o=[];for(let k=0;k<n;k++){e[k]=poly[2*k];o[k]=poly[2*k+1];}const ee=mul(e,e,true),oo=mul(o,o,true);poly=ee.map((v,k)=>norm(v-(k?oo[k-1]:B*oo[n-1])));}
 const mat=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>i>=j?odd[i-j]:B*odd[d+i-j]));let denom=1n,sign=1n;
 for(let k=0;k<d-1;k++){if(mat[k][k]===0n){const r=mat.findIndex((v,i)=>i>k&&v[k]!==0n);if(r<0)break;[mat[k],mat[r]]=[mat[r],mat[k]];sign=-sign;}const pivot=mat[k][k];for(let i=k+1;i<d;i++)for(let j=k+1;j<d;j++){const n=mat[i][j]*pivot-mat[i][k]*mat[k][j];if(n%denom)throw Error("Bareiss not exact");mat[i][j]=n/denom;}denom=pivot;}
 const det=norm(sign*mat[d-1][d-1]);if(det!==poly[0])throw Error("independent norm mismatch");return {base,degree:d,exponentBits:E.toString(2).length,odd:odd.map(String),norm:String(det),gcd:String(gcd(det,N)),denominatorGcd:String(gcd(4n**BigInt(d)-B,N))};
}
module.exports={towerNorm};
