"use strict";
function auditStreaming(n,order,rows,c){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function inv(a,m){let x=1n,y=0n,b=m;while(b){const q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("unit");return (x%m+m)%m;}
 function power(a,e,m){let v=1n;while(e){if(e%2n)v=v*a%m;a=a*a%m;e/=2n;}return v;}
 let M=BigInt(order.modulus);const steps=[];
 for(const r of rows){const m=BigInt(r.modulus),g=gcd(M,m),t=m/g,coef=t===1n?0n:inv(M/g,t),by=new Map(),z=n%m;let a=1n,len=0;
  do{const k=a%g,v=by.get(k)||[];v.push(a);by.set(k,v);a=a*z%m;if(++len>r.degree)throw Error("period");}while(a!==1n);
  steps.push({M,m,g,t,coef,by});M*=t;
 }
 if(String(M)!==c.modulus)throw Error("combined modulus");let count=0,min=M+1n,product=1n,chunk=1n;
 function visit(i,a){if(i===steps.length){if(a!==1n){if(a<min)min=a;chunk*=a;}if(++count%12===0){product=product*(chunk%n)%n;chunk=1n;}return;}
  const s=steps[i];for(const b of s.by.get(a%s.g)||[]){let v=(b-a)/s.g*s.coef%s.t;if(v<0n)v+=s.t;visit(i+1,a+s.M*v);}}
 for(const x of order.residues.map(BigInt).reverse())visit(0,x);
 product=product*(chunk%n)%n;const period=BigInt(c.period),N=n%M;
 if(power(N,period,M)!==1n)throw Error("closure");let d=c.period;
 for(let q=2;q*q<=d;q++)if(d%q===0){if(power(N,period/BigInt(q),M)===1n)throw Error("short period");while(d%q===0)d/=q;}
 if(d>1&&power(N,period/BigInt(d),M)===1n)throw Error("last period factor");
 const reps=new Set(c.coset_representatives.map(BigInt));if(reps.size!==c.coset_representatives.length||BigInt(reps.size)*period!==BigInt(count))throw Error("coset count");
 const base=new Set(order.residues.map(BigInt));if(!base.has(1n)||[...base].some(a=>!base.has(a*(n%BigInt(order.modulus))%BigInt(order.modulus))))throw Error("base stability");
 for(const s of reps){if(!base.has(s%BigInt(order.modulus))||steps.some(t=>!((t.by.get(s%t.g)||[]).includes(s%t.m))))throw Error("orbit outside CRT constraints");
  let a=s;for(let j=1;j<c.period;j++){a=a*N%M;if(reps.has(a))throw Error("overlapping orbits");}}
 const k=BigInt(c.primitive_cap-1),T=M+1n;
 if(String(count)!==c.classes||c.checked!==count-1||String(min)!==c.smallest||String(product)!==c.product||gcd(n,product)!==1n||T**k>n||T**(k+1n)<=n)throw Error("exclusion certificate");
 return {method:"recursive distinct CRT lifts, exact multiplicative order, disjoint coset representatives and independently grouped class product",classes:count,minimum:String(min),product:String(product),gcd:"1",primitive_cap:Number(k)+1};
}
module.exports={auditStreaming};

if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const {auditOrders}=require("./verify-1119-partial-orders.js"),{auditDiagonal}=require("./verify-diagonal-witnesses.js"),{jointResidueCensus}=require("./joint-cyclotomic-census.js");
 const b=read("1119-partial-orders.json"),n=BigInt(b.cofactor);auditOrders(n,b.orders);
 for(const f of process.argv.slice(2)){const item=read(f),zs=item.degrees.map(d=>read("1119-synchronized-degree-"+d+".json"));for(const z of zs)auditDiagonal(n,z.ext,z.joint);
  const rows=zs.map(z=>z.joint),c=jointResidueCensus(n,b.orders,rows),a=auditStreaming(n,b.orders,rows,c);if(JSON.stringify(c)!==JSON.stringify(item.census)||JSON.stringify(a)!==JSON.stringify(item.audit))throw Error("streaming certificate mismatch");console.log(f,c.classes,c.primitive_cap);}
}
