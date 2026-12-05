// Replay all sign classifications in finite fields with ord_h(2)<=19.
import {readFileSync} from 'node:fs';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function factors(n){let a=[];for(let p=2;p*p<=n;p++){if(n%p)continue;a.push(p);while(n%p===0)n/=p;}if(n>1)a.push(n);return a;}
function order(h){let u=2%h,n=1;while(u!==1){u=u*2%h;n++;}return n;}
function primitive(n){
 const q=2**n;
 function mul(x,y,P){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=q)x^=P;}return r;}
 function pow(x,e,P){let r=1;while(e){if(e%2)r=mul(r,x,P);e=Math.floor(e/2);if(e)x=mul(x,x,P);}return r;}
 const pp=factors(q-1);
 for(let k=1;k<q;k+=2){let P=q+k;if(pow(2,q-1,P)===1&&pp.every(p=>pow(2,(q-1)/p,P)!==1))return {q,P,mul:(x,y)=>mul(x,y,P),pow:(x,e)=>pow(x,e,P)};}
 throw Error("primitive polynomial");
}
function check(rows){
 const fields=new Map(),verified=[];
 for(let {a,h,geometric} of rows){let n=order(h);if(n>19)continue;
  if(!fields.has(n))fields.set(n,primitive(n));const {q,P,mul,pow}=fields.get(n);
  const w=pow(2,(q-1)/h),sums=new Map(),tags=new Set();let lambda=1;
  for(let j=1;j<h;j++){lambda=mul(lambda,w);let u=1^lambda,T=mul(lambda,pow(u,q-3));
   if(tags.has(T))continue;tags.add(T);
   const y=pow(u,2*h);if(mul(y,pow(T,h))!==1)throw Error("critical parameter");
   sums.set(y,(sums.get(y)||0)^T);}
  if(tags.size!==(h-1)/2)throw Error("reciprocal tags");let alt=[...sums.values()].every(x=>x===0);
  if(alt!==(geometric==="alternating"))throw Error("sign mismatch a="+a);
  verified.push({a,field_degree:n,modulus:P,critical_values:sums.size,alternating:alt});
 }return verified;
}
console.log(JSON.stringify(check(JSON.parse(readFileSync(process.argv[2],"utf8"))),null,2));
