"use strict";
function independentJointCensus(n,order,rows,certificate){
 function abs(a,b){while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;}
 function inv(a,m){let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("CRT unit");return (x%m+m)%m;}
 let classes=order.residues.map(BigInt),M=BigInt(order.modulus);
 for(const row of rows){
  const m=BigInt(row.modulus),step=n%m,G=abs(M,m),t=m/G,iM=t===1n?0n:inv(M/G,t);
  const byResidue=new Map();let e=1n,j=0;
  do{const key=e%G,list=byResidue.get(key)||[];list.push(e);byResidue.set(key,list);e=e*step%m;if(++j>row.degree)throw Error("orbit degree");}while(e!==1n);
  const out=[];for(const x of classes){const choices=byResidue.get(x%G)||[];for(const b of choices){let a=((b-x)/G*iM)%t;if(a<0n)a+=t;out.push(x+M*a);}}
  M*=t;classes=out;
 }
 if(String(M)!==certificate.modulus||String(classes.length)!==certificate.classes)throw Error("CRT total");
 const left=new Set(classes);if(left.size!==classes.length)throw Error("duplicate CRT solution");
 const step=n%M;
 for(const rep of certificate.coset_representatives){let v=BigInt(rep);for(let i=0;i<certificate.period;i++){if(!left.delete(v))throw Error("unexpected orbit residue");v=v*step%M;}if(v!==BigInt(rep))throw Error("orbit closure");}
 if(left.size)throw Error("missing classes");
 let minimum=M+1n,product=1n;const reverse=classes.reverse();for(let i=0;i<reverse.length;i+=12){let b=1n;for(let j=i;j<Math.min(i+12,reverse.length);j++){const x=reverse[j];if(x===1n)continue;if(x<minimum)minimum=x;b*=x;}product=product*(b%n)%n;}
 if(String(product)!==certificate.product||abs(n,product)!==1n||String(minimum)!==certificate.smallest||certificate.checked!==classes.length-1)throw Error("exclusion");
 const k=certificate.primitive_cap-1,T=M+1n;if(!(T**BigInt(k)<=n&&n<T**BigInt(k+1)))throw Error("factor bound");
 return {method:"CRT intersection enumerated by common residue, compared to every cyclic orbit; reverse grouped residue product",classes:classes.length,minimum:String(minimum),product:String(product),gcd:"1",primitive_cap:k+1};
}
module.exports={independentJointCensus};
