function fib(n){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d];}
function luc(n){const [a,b]=fib(n);return 2n*b-a;}
function mobiusLucas(S){let up=1n,down=1n;for(let m=0;m<2**S.length;m++){let d=1,odd=S.length%2;for(let i=0;i<S.length;i++)if(m&(1<<i)){d*=S[i];odd=1-odd;}if(odd)down*=luc(d);else up*=luc(d);}if(up%down)throw Error("primitive");return up/down;}
function smallPrimes(B){const a=new Uint8Array(B+1),out=[];for(let p=2;p<=B;p++)if(!a[p]){out.push(p);if(p*p<=B)for(let q=p*p;q<=B;q+=p)a[q]=1;}return out;}function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function mpow(a,n,p){let r=1n;while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n;}return r;}
function strong(n,a){if(n<3n)return n===2n;let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}let v=mpow(a,d,n);if(v===1n||v===n-1n)return true;for(let j=1;j<s;j++){v=v*v%n;if(v===n-1n)return true;}return false;}

function tracePower(P,e,n) {
 // In the basis (X,1), X^2=PX-1. Both coefficients are reduced after multiplication.
 const rr=x=>((x%n)+n)%n;
 function mul(a,b){const t=a[0]*b[0];return [rr(t*P+a[0]*b[1]+a[1]*b[0]),rr(a[1]*b[1]-t)];}
 let r=[0n,1n],v=[1n,0n];while(e){if(e&1n)r=mul(r,v);v=mul(v,v);e>>=1n;}return r;
}
function completeOrders(n,facMinus,facPlus){
 const w=[],F=facMinus.reduce((v,[p,e])=>v*BigInt(p)**BigInt(e),1n),G=facPlus.reduce((v,[p,e])=>v*BigInt(p)**BigInt(e),1n);
 for(const [q] of facMinus){
   let a=2n;while(true){if(a>100n)throw Error("minus witness");const v=mpow(a,(n-1n)/BigInt(q),n);
    if(gcd(v-1n,n)===1n&&mpow(v,BigInt(q),n)===1n){w.push([q,Number(a)]);break;}a++;}
 }
 let P=3n,plus;
 for(;P<64n;P++){if(gcd(n,2n*(P*P-4n))!==1n)continue;
   const pow=tracePower(P,n+1n,n);if(pow[0]!==0n||pow[1]!==1n)continue;
   if(facPlus.every(([q])=>{const v=tracePower(P,(n+1n)/BigInt(q),n);return gcd(n,gcd(v[0],v[1]-1n))===1n;})){plus=Number(P);break;}
 }
 if(!plus)throw Error("plus witness");
 function eg(a,b){let x=1n,y=0n;while(b){const d=a/b;[a,b]=[b,a-d*b];[x,y]=[y,x-d*y];}return [a,x]}
 const [common,coef]=eg(F,G),M=F*(G/common);
 const z=((-2n/common*coef)%(G/common)+(G/common))%(G/common),r=1n+F*z;
 if((r-1n)%F||(r+1n)%G||(M+1n-1n)%F)throw Error("CRT");
 return {minus:facMinus,plus:facPlus,minus_product:String(F),plus_product:String(G),minus_witnesses:w,quadratic_parameter:plus,modulus:String(M),residues:["1",String(r)]};
}function independentTrace(P,e,n){
 let a=2n,b=P;
 for(const t of e.toString(2)){
  const c=((a*b-P)%n+n)%n;
  if(t==="1"){a=c;b=((b*b-2n)%n+n)%n;}else{a=((a*a-2n)%n+n)%n;b=c;}
 }
 return a;
}
function auditOrders(n,row){
 for(const [m,fac] of [[n-1n,row.minus],[n+1n,row.plus]]){
   for(const [q,e] of fac){let u=BigInt(q);for(let i=2n;i*i<=u;i++)if(u%i===0n)throw Error("nonprime order factor");if(m%u**BigInt(e)!==0n||m%u**BigInt(e+1)===0n)throw Error("incorrect valuation");}
 }
 for(const [q,seed] of row.minus_witnesses){const a=BigInt(seed);
   if(mpow(a,n-1n,n)!==1n||gcd(n,mpow(a,(n-1n)/BigInt(q),n)-1n)!==1n)throw Error("multiplicative order");}
 const P=BigInt(row.quadratic_parameter);
 if(gcd(n,2n*(P*P-4n))!==1n||independentTrace(P,n+1n,n)!==2n)throw Error("norm-one order");
 for(const [q] of row.plus)if(gcd(n,independentTrace(P,(n+1n)/BigInt(q),n)-2n)!==1n)throw Error("incomplete norm-one order");
 const rebuilt=completeOrders(n,row.minus,row.plus);
 if(JSON.stringify(rebuilt)!==JSON.stringify(row))throw Error("order or CRT mismatch");
 return true;
}function screenOrderClasses(n,order,lo,hi){
 if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||lo>=hi)throw Error("invalid interval");
 const M=BigInt(order.modulus),r=BigInt(order.residues[1]);
 const starts=[M+1n+M*BigInt(lo),r+M*BigInt(lo)],stats=[];
 for(const begin of starts){
  let x=begin,hits=[];for(let i=lo;i<hi;i++,x+=M)if(n%x===0n)hits.push(String(x));
  let product=1n,chunk=1n;
  for(let i=0;i<hi-lo;i++){chunk*=begin+BigInt(i)*M;if((i&15)===15||i+1===hi-lo){product=product*chunk%n;chunk=1n;}}
  const g=gcd(n,product);if(!hits.length&&g!==1n)throw Error("nontrivial progression gcd "+g);
  stats.push({first:String(begin),last:String(begin+BigInt(hi-lo-1)*M),hits,product:String(product),gcd:String(g)});
 }
 return {lo,hi,data:stats};
}
module.exports={auditOrders,screenOrderClasses,mobiusLucas};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));const v=read("1119-partial-orders.json"),n=BigInt(v.cofactor),q=BigInt(v.known_factor);
 if(mobiusLucas(v.support)!==q*n)throw Error("primitive quotient");for(let j=2n;j*j<=q;j++)if(q%j===0n)throw Error("small factor composite");
 for(const row of [v.old_orders,v.orders])auditOrders(n,row);
 const T=BigInt(v.minimum_prime_divisor),K=BigInt(v.maximum_cofactor_prime_factors);if(T**K>n||T**(K+1n)<=n)throw Error("log cap");
 if(process.argv.includes("--replay-old-screen"))for(const name of ["1119-orders-interval-1.json","1119-orders-interval-2.json"]){const z=read(name),x=screenOrderClasses(n,v.old_orders,z.lo,z.hi);if(JSON.stringify(x)!==JSON.stringify(z))throw Error("interval "+name);}
 console.log("Both order certificates accepted, primitive quotient cap",v.maximum_primitive_prime_factors);
}
