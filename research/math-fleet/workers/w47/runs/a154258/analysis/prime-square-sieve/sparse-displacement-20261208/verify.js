'use strict';
// Independent BigInt and trial-division replay, no probabilistic primality.
const cert={"3":{"a":"2","factors":[["2",1]]},"5":{"a":"2","factors":[["2",2]]},"7":{"a":"3","factors":[["2",1],["3",1]]},"11":{"a":"2","factors":[["2",1],["5",1]]},"13":{"a":"2","factors":[["2",2],["3",1]]},"17":{"a":"3","factors":[["2",4]]},"19":{"a":"2","factors":[["2",1],["3",2]]},"23":{"a":"5","factors":[["2",1],["11",1]]},"29":{"a":"2","factors":[["2",2],["7",1]]},"37":{"a":"2","factors":[["2",2],["3",2]]},"43":{"a":"3","factors":[["2",1],["3",1],["7",1]]},"53":{"a":"2","factors":[["2",2],["13",1]]},"61":{"a":"2","factors":[["2",2],["3",1],["5",1]]},"79":{"a":"3","factors":[["2",1],["3",1],["13",1]]},"89":{"a":"3","factors":[["2",3],["11",1]]},"103":{"a":"5","factors":[["2",1],["3",1],["17",1]]},"137":{"a":"3","factors":[["2",3],["17",1]]},"179":{"a":"2","factors":[["2",1],["89",1]]},"229":{"a":"6","factors":[["2",2],["3",1],["19",1]]},"449":{"a":"3","factors":[["2",6],["7",1]]},"1097":{"a":"3","factors":[["2",3],["137",1]]},"1409":{"a":"3","factors":[["2",7],["11",1]]},"2819":{"a":"2","factors":[["2",1],["1409",1]]},"2969":{"a":"3","factors":[["2",3],["7",1],["53",1]]},"5639":{"a":"7","factors":[["2",1],["2819",1]]},"11279":{"a":"7","factors":[["2",1],["5639",1]]},"39847":{"a":"5","factors":[["2",1],["3",1],["29",1],["229",1]]},"159389":{"a":"2","factors":[["2",2],["39847",1]]},"201893":{"a":"2","factors":[["2",2],["17",1],["2969",1]]},"403787":{"a":"2","factors":[["2",1],["201893",1]]},"1046657":{"a":"3","factors":[["2",7],["13",1],["17",1],["37",1]]},"4745623":{"a":"3","factors":[["2",1],["3",1],["7",1],["103",1],["1097",1]]},"294550873":{"a":"5","factors":[["2",3],["3",1],["7",1],["11",1],["159389",1]]},"4114711415669997451":{"a":"2","factors":[["2",1],["3",1],["5",2],["7",1],["11",1],["19",1],["23",1],["179",1],["11279",1],["403787",1]]},"41127087327535081":{"a":"7","factors":[["2",3],["3",2],["5",1],["23",1],["1046657",1],["4745623",1]]},"5527550599430886094914948472364611":{"a":"2","factors":[["2",1],["3",4],["5",1],["7",1],["11",1],["19",1],["23",1],["43",1],["53",1],["61",1],["79",1],["449",1],["41127087327535081",1]]}};
function generate(cert){
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const pow=(a,e,m)=>{let v=1n;while(e){if(e&1n)v=v*a%m;a=a*a%m;e>>=1n}return v};
 const proven=new Set(["2"]);
 function verify(n){
  let s=String(n);if(proven.has(s))return;
  let c=cert[s];check(c&&n>2n,"missing prime node "+s);
  let a=BigInt(c.a),prod=1n,old=1n;
  check(a>1n&&a<n&&pow(a,n-1n,n)===1n,"Fermat");
  for(let [p0,e] of c.factors){let p=BigInt(p0);check(p>old&&p<n&&e>0,"factor order");old=p;verify(p);prod*=p**BigInt(e);check((n-1n)%p===0n&&gcd(pow(a,(n-1n)/p,n)-1n,n)===1n,"Lucas");}
  check(prod===n-1n,"complete factorization");proven.add(s);
 }
 function spf(n){for(let p=3;p*p<=n;p+=2)if(n%p===0)return p;return n}
 function shifts(B){
  let f=[0,1];while(f[f.length-1]<=B+2)f.push(f[f.length-1]+f[f.length-2]);let h=new Set();
  for(let j=2;j<f.length&&f[j]*f[j]+1<=B+2;j++)for(let i=2;i<f.length&&f[i]+f[j]*f[j]<=B+2;i++)if((f[i]%2||f[j]%2)&&!( (f[i]+f[j]*f[j])%2))h.add(f[i]+f[j]*f[j]);
  return [...h].sort((a,b)=>a-b)
 }
 let rows=[];
 let roots={16:"294550873",32:"4114711415669997451",64:"5527550599430886094914948472364611",128:"5527550599430886094914948472364611"};
 for(let B of [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1000000]){
  let h=shifts(B),P=2n,prod=1n;
  for(let v of h)if(v>4){let q=BigInt(spf(v-3));check(q>1n&&BigInt(v-3)%q===0n,"cover factor");P=lcm(P,q);prod*=BigInt(v-3);}
  while(P<2n*BigInt(B+1))P*=2n;
  let A=P-1n,D=A*A-2n,Q=P*D,b=Q-A;
  check(P<=2n*BigInt(B+1)*prod&&Q<P**3n&&b>BigInt(B)+D&&gcd(b,Q)===1n,"modulus");
  let ds={};for(let v of h){let q=v===2?b:v===4?D:gcd(P,BigInt(v-3)), r=b*b+2n-BigInt(v);check(q>1n&&q<r&&r%q===0n,"proper divisor");if(v!==2)check(Q%q===0n,"period");ds[v]=String(q);}
  let row={B,shifts:h,P:String(P),A:String(A),D:String(D),Q:String(Q),b:String(b),divisors_at_b:ds};
  if(roots[B]){let m=BigInt(roots[B]);verify(m);check(m>=b&&(m-b)%Q===0n,"root in class");for(let v of h){let r=m*m+2n-BigInt(v),q=v===2?m:BigInt(ds[v]);check(q>1n&&q<r&&r%q===0n,"root divisor");}row.root=String(m);row.k=Number((m-b)/Q);}
  rows.push(row);
 }
 check(proven.size===37,"all 36 recursive nodes");
 check(rows.reduce((s,r)=>s+r.shifts.length,0)===1239,"count");
 check(rows.at(-1).Q.length===481,"size");
 return {rows,lucas:cert,scope:"Exact integer sparse progression and fully recursive Lucas certificates for the four rows B<=128; no claim of prime roots for other rows."}
}
const report=generate(cert);
console.log(JSON.stringify(report));
