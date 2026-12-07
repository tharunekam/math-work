'use strict';
const fs=require('node:fs'),P=require('node:path');
const input=JSON.parse(fs.readFileSync(P.join(__dirname,'facets.json'),'utf8'));
const E=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486,574],M=new Map();
function put(n,k,b){M.set(n+','+k,b);}
[36,62,91,126,168,214,269,333,404,484].forEach((x,i)=>put(i+9,8,x));
[68,96,130,171,217,272,334,404,485].forEach((x,i)=>put(i+10,7,x));
[54,84,121,163,212,267,330,402,483].forEach((x,i)=>put(i+10,9,x));
function choose2(x){return x*(x-1)/2;}function choose3(x){return x*(x-1)*(x-2)/6;}
function col(o,r,m){return [choose3(o),choose2(o)*r,o*choose2(r),choose3(r),m*o*r,m*choose2(r)];}
function cap(n,k){let b=E[n];for(let v=1;v<=k;v++)b=Math.min(b,M.get(n+','+v)??b);return b;}
function check(s){const {n,K,alpha,beta,rhs,den,dual}=s,N=n-1-K,D=BigInt(den),A=Array(6).fill(0n);let B=0n;
 for(const q of dual){let C,b;const t=q.tag;if(typeof t==='string'){if(t!=='orbit4')throw Error('orbit');C=[0,0,0,0,1,0];b=1;}
 else if(t[0]==='full'){C=col(K,N,1);b=cap(n,K);}
 else {const cloned=t[0]==='copies',[o,r,m]=cloned?t.slice(1):t;if(o<0||o>K||r<0||r>N||m<0||(!cloned&&m>1)||cloned&&m<2)throw Error('sampling');C=col(o,r,m);b=cap(o+r+m,m?Math.max(o,m-1):0)-choose2(m)*o;}
 if(b!==q.b||JSON.stringify(C)!==JSON.stringify(q.a))throw Error('cap');const u=BigInt(q.num),v=BigInt(q.den);if(u<0n||v<1n||D%v)throw Error('weight');const w=u*(D/v);
 for(let j=0;j<6;j++)A[j]+=w*BigInt(C[j]);B+=w*BigInt(b);}
 const obj=col(K,N,1).map((x,j)=>BigInt(x*(alpha+(j>=4?beta:0)))*D);
 if(!obj.every((x,i)=>A[i]>=x)||String(B)!==rhs||Number(B/D)!==s.cap)throw Error('final');return {order:n,marked:K,alpha,beta,upper:s.cap,numerator:String(B),denominator:String(D)};
}
console.log(JSON.stringify(input.map(check),null,2));
