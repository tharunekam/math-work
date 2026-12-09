// Exact sharp denominator-chain examples.
function sharp(){
 const gcd=(a,b)=>b?gcd(b,a%b):a,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,pow=(a,k)=>{let z=[1n,0n];for(let j=0;j<k;j++)z=mul(z,a);return z;};
 let cases=0,steps=0,midpoints=0;
 for(let r=1;r<=15;r++)for(let s=1;s<=15;s++){if(gcd(r,s)!==1||(r+s)%2!==1)continue;const v=[BigInt(r),BigInt(s)],w=[v[0],-v[1]],q=N(v),[a,b]=mul(v,v);for(let m=1;m<=10;m++){let seq=[];for(let j=0;j<=m;j++){let z=mul(pow(v,j),pow(w,m-j));if(N(z)!==q**BigInt(m))throw Error("sharp");let p=q**BigInt(Math.min(j,m-j));if(z.some(x=>x%p))throw Error("midpoint");midpoints++;if(j){let [x,y]=seq[j-1];if(q*z[0]!==a*x-b*y||q*z[1]!==b*x+a*y)throw Error("rotation");steps++;}seq.push(z);}cases++;}}
 return {cases,steps,midpoints};
}
console.log(JSON.stringify(sharp(),null,2));
