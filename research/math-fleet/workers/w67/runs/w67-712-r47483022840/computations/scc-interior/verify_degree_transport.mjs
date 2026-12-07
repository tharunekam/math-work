const sum=(xs,f)=>xs.reduce((n,x,i)=>n+f(x,i),0n),abs=x=>x<0n?-x:x;
function test(p,q,s,t,a,b){
 const n=p.length,m=q.length,A=sum(p,x=>x),B=sum(q,x=>x),P=A*B;
 const four=x=>sum(p,(pi,i)=>pi*sum(p,(pk,k)=>pk*sum(q,(qj,j)=>qj*x[i][j]*x[k][j])**2n));
 const y=t.map((row,i)=>row.map((v,j)=>sum(p,(pk,k)=>pk*sum(q,(ql,l)=>ql*t[i][l]*t[k][l]*t[k][j]))));
 const testCost=sum(p,(pi,i)=>pi*sum(q,(qj,j)=>qj*(
   s[i][j]*(a[i]+b[j])-abs(y[i][j]-a[i]-b[j]))));
 const actual=four(s),trial=four(t),tangent=4n*sum(p,(pi,i)=>pi*sum(q,(qj,j)=>qj*s[i][j]*y[i][j]))-3n*trial;
 const lower=4n*testCost-3n*trial;if(lower>tangent||tangent>actual)throw Error("transport tangent");
 return {gap:actual-lower,p4:P*P};
}
let cases=0,sharp=0;
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let seed=0;seed<2;seed++){
 const p=Array.from({length:n},(_,i)=>BigInt(1+(i+seed)%3)),q=Array.from({length:m},(_,j)=>BigInt(1+(j+2*seed)%4)),x=p.map((_,i)=>q.map((_,j)=>(mask&(1<<(i*m+j)))?1n:-1n));
 const t=p.map((_,i)=>q.map((_,j)=>BigInt(((i+2*j+seed+mask)%3)-1)));
 const a=p.map((_,i)=>BigInt((i+mask+2*seed)%7-3)),b=q.map((_,j)=>BigInt((j+mask+seed)%5-2));
 if(test(p,q,x,t,a,b).gap===0n)sharp++;cases++;
}
const p=[1n,1n],q=[1n,1n],x=[[-1n,1n],[1n,1n]];if(test(p,q,x,x,[0n,4n],[-2n,2n]).gap!==0n)throw Error("sharp capacity example");
console.log(JSON.stringify({cases,sharp,explicitCapacityExample:"exact equality"},null,2));
