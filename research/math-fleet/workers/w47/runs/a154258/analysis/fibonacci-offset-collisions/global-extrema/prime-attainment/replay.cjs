
function enumerateSmallPrimes(bound){
 const sieve=new Uint8Array(bound+1),result=[];for(let p=2;p<=bound;p++)if(!sieve[p]){result.push(p);if(p*p<=bound)for(let j=p*p;j<=bound;j+=p)sieve[j]=1}return result;
}
function certifyAll(request){
 const trial=enumerateSmallPrimes(Math.ceil(Math.sqrt(Math.max(...request.slice(-3))))+1);
 function factor(n){let f=[];for(const p of trial){if(p*p>n)break;if(n%p)continue;let e=0;do{n/=p;e++}while(n%p===0);f.push([p,e])}if(n>1)f.push([n,1]);return f}
 function pow(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}
 function gcd(a,b){while(b){let r=a%b;a=b;b=r}return a<0n?-a:a}
 const table=new Map();function build(p){if(table.has(p)||p===2)return;let n=BigInt(p),e=n-1n,f=factor(p-1);for(const [q] of f)build(q);
  let gen=2n;while(gen<n){if(pow(gen,e,n)===1n&&f.every(([q])=>gcd(pow(gen,e/BigInt(q),n)-1n,n)===1n))break;gen++}if(gen===n)throw Error("Lucas failed "+p);
  table.set(p,[p,Number(gen),f]);}for(const p of request)build(p);return [...table.values()].sort((a,b)=>a[0]-b[0]);
}
function replayAll(rows,wanted){
 function modularPower(a,e,n){let acc=1n;for(const bit of e.toString(2)){acc=acc*acc%n;if(bit==="1")acc=acc*a%n}return acc}
 function gg(a,b){return b===0n?(a<0n?-a:a):gg(b,a%b)}
 let proven=new Set([2]),edges=0,exponents=0;for(const [p,g,fs] of rows){
  if(!Number.isSafeInteger(p)||!Number.isSafeInteger(g)||proven.has(p)||p<=2||g<2||g>=p)throw Error("domain");
  const N=BigInt(p),a=BigInt(g),h=N-1n;let factorization=1n,prev=0;
  for(const [q,k] of fs){if(!proven.has(q)||q<=prev||!Number.isInteger(k)||k<1)throw Error("factor DAG");prev=q;factorization*=BigInt(q)**BigInt(k);edges++;exponents+=k;
   if(gg(N,modularPower(a,h/BigInt(q),N)-1n)!==1n)throw Error("Lucas gcd")}
  if(factorization!==h||modularPower(a,h,N)!==1n)throw Error("Lucas equality");proven.add(p);}
 for(const p of wanted)if(!proven.has(p))throw Error("missing target");return {verified: wanted.length,nodes:proven.size,edges,factors_with_multiplicity:exponents};
}
function exactFiber(d){
 const D=BigInt(d),h=27444067n*D,f=[0n,1n];while(f.at(-1)<=h)f.push(f.at(-1)+f.at(-2));let mp=new Map();
 for(let i=2;f[i]<=h;i++)for(let j=2;f[j]**2n<=h;j++){if(f[i]%2n===0n&&f[j]%2n===0n)continue;let s=f[i]+f[j]**2n;if(!mp.has(s))mp.set(s,[]);mp.get(s).push([i,j])}
 return [...mp].filter(([u])=>mp.has(u+D)).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([u,ij])=>[String(u),ij,String(u+D),mp.get(u+D)]);
}
function primeByDivision(n){if(!Number.isSafeInteger(n)||n<2)return false;if(n%2===0)return n===2;for(let p=3;p*p<=n;p+=2)if(n%p===0)return false;return true}
function attain(positions){
 let data=positions.map(d=>({d:Number(d),rows:exactFiber(d)})),best=null,bestAbove=null,found=[];
 for(let e of data){const {d,rows}=e;for(let sign of [-1,1]){const max=Number(rows.at(-1)[sign<0?0:2]);if(max>2000000)continue;let lb=Math.ceil(max/2);if(sign>0&&d%3===2)continue;for(let m=lb;m<=1000000;m++){
 if(!primeByDivision(m))continue;let p=m*m+sign*d;if(!primeByDivision(p))continue;let row={d,sign,m,p,first_allowed_root:lb,maximum_original_offset:max,rows};found.push(row);if(!best||m<best.m)best=row;if(sign>0&&(!bestAbove||m<bestAbove.m))bestAbove=row;break;}
 }}return {best,bestAbove,found:found.map(({rows,...v})=>v),domains:data.map(z=>[z.d,z.rows.length,z.rows.at(-1)[0],z.rows.at(-1)[2]])};
}function cappedWitnesses(limit,rows){
 const primes=enumerateSmallPrimes(limit+1),mRoots=primes.filter(x=>x<=limit),winners=[],audit=[];
 for(const {d,sign,first_allowed_root} of rows){let passing=0,divisions=0,rejected=0,first=null,last=null;
  for(const m of mRoots){if(m<first_allowed_root)continue;let n=m*m+sign*d,div=0;
  for(const q of primes){if(q*q>n)break;divisions++;if(n%q===0){div=q;break}}
  if(div){if(!(div>1&&div<n&&n%div===0))throw Error("composite certificate");rejected++;continue}
  winners.push([m,n,sign*d]);if(first===null)first=m;last=m;passing++;}
  audit.push({d,sign,first_allowed_root,prime_roots_with_full_geometry:passing+rejected,prime_competitors:passing,composites_certified_by_proper_divisor:rejected,trial_divisions:divisions,first,last});}
 return {audit,winners};
}
const magnitudes=[1160,20740,372104,6677060,119814920,2149991428,38580030728,692290561604],example=attain(magnitudes),dom=example.domains.flatMap(([d,,lower,upper])=>[[-1,lower],[1,upper]].filter(([,v])=>Number(v)<=2000000).map(([sign,v])=>({d,sign,first_allowed_root:Math.ceil(Number(v)/2)}))),result=cappedWitnesses(1000000,dom);
const fs=require("node:fs"),path=require("node:path"),files=fs.readdirSync(__dirname),tab=files.filter(x=>x.startsWith("lucas-")&&x.endsWith(".json")).sort().flatMap(f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")));
const wanted=[...new Set(result.winners.flatMap(([m,p])=>[m,p]))].sort((a,b)=>a-b),replayed=replayAll(tab,wanted);if(result.winners.length!==18340||replayed.nodes!==61298)throw Error("census");
const saved=files.filter(x=>x.startsWith("prime-pairs-")).sort().flatMap(f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")));if(JSON.stringify(saved)!==JSON.stringify(result.winners))throw Error("prime row mismatch");
console.log(JSON.stringify({pairs:result.winners.length,roots:new Set(result.winners.map(w=>w[0])).size,examples:[example.best.m,example.best.p,example.bestAbove.m,example.bestAbove.p],replayed,exit:0},null,2));
