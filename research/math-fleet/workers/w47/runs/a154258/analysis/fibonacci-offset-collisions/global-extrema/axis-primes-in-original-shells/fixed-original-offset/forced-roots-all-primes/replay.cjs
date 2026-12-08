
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

function packLucas(rows){
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",buf=[];
 function put(n){if(!Number.isSafeInteger(n)||n<0)throw Error("unsigned integer required");while(n>=128){buf.push(128+n%128);n=Math.floor(n/128)}buf.push(n)}
 let last=0;for(const [p,g,fs]of rows){put(p-last);last=p;put(g);put(fs.length);let prev=0;for(const [q,e]of fs){put(q-prev);prev=q;put(e)}}
 let out="";for(let i=0;i<buf.length;i+=3){const v=(buf[i]<<16)|((buf[i+1]||0)<<8)|(buf[i+2]||0);
 out+=abc[(v>>18)&63]+abc[(v>>12)&63]+(i+1<buf.length?abc[(v>>6)&63]:"=")+(i+2<buf.length?abc[v&63]:"=")}
 return out;
}
function unpackLucas(s){let abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",bytes=[];
 s=s.trim();if(s.length%4)throw Error("base64");for(let i=0;i<s.length;i+=4){let a=abc.indexOf(s[i]),b=abc.indexOf(s[i+1]),c=abc.indexOf(s[i+2]),d=abc.indexOf(s[i+3]);
 if(a<0||b<0||c<0&&s[i+2]!=="="||d<0&&s[i+3]!=="=")throw Error("alphabet");
 let v=(a<<18)|(b<<12)|(Math.max(c,0)<<6)|Math.max(d,0);bytes.push(v>>16);if(c>=0)bytes.push((v>>8)&255);if(d>=0)bytes.push(v&255)}
 let at=0;function get(){let n=0,r=1;for(;;){if(at>=bytes.length)throw Error("truncated");const k=bytes[at++];n+=(k%128)*r;if(!Number.isSafeInteger(n))throw Error("overwide");if(k<128)return n;r*=128}}
 const rows=[];let p=0;while(at<bytes.length){p+=get();const g=get(),z=get(),fs=[];let q=0;for(let i=0;i<z;i++){q+=get();fs.push([q,get()])}rows.push([p,g,fs])}return rows
}

const fs=require("node:fs"),P=require("node:path"),base=__dirname;
const read=p=>JSON.parse(fs.readFileSync(P.join(base,p),"utf8"));
const parts=n=>Array.from({length:n},(_,i)=>String(i).padStart(2,"0"));
const list=read("shifts.json"),records=parts(12).flatMap(k=>read("records-"+k+".json"));
const fact=new Map(read("composites/manifest.json").files.flatMap(k=>read("composites/"+k)));
const established=parts(10).flatMap(k=>read("../one-million/witnesses-"+k+".json")).filter(r=>!r[1]).map(r=>r[0]);
if(established.join()!==records.map(x=>x[0]).join())throw Error("original root list");
let fib=[0,1];while(fib.at(-1)<5e12)fib.push(fib.at(-1)+fib.at(-2));const shifts=new Map;
for(let j=2;fib[j]**2<=1e12+8;j++)for(let i=2;fib[i]+fib[j]**2<=1e12+8;i++){
 const v=fib[i]+fib[j]**2;if(v===11||v%2!==1)continue;if(!shifts.has(v))shifts.set(v,[]);shifts.get(v).push([i,j])}
const vs=[...shifts.keys()].sort((a,b)=>a-b);if(vs.join()!==list.map(r=>r[0]).join())throw Error("shift domain");
const axes=new Set();for(const v of [fib.slice(2),fib.slice(2).map(f=>f*f)]){
 for(let i=1;i<v.length&&v[i]-v[i-1]<=1e12+8;i++)for(let j=i-1;j>=0;j--){const d=v[i]-v[j];if(d>1e12+8)break;axes.add(d)}}
const small=enumerateSmallPrimes(2000),wanted=new Set,hist={},nMatch={},totals={roots:0,tested:0,small:0,large:0,prime:0,labels:0};
for(const [m,ids,matching]of records){totals.roots++;wanted.add(m);if(m*m+11>=(m+1)**2||m*m+11<=450)throw Error("input");
 const pos=new Set(ids),div=new Map(fact.get(m));if(pos.size!==ids.length)throw Error("duplicate prime");hist[pos.size]=(hist[pos.size]||0)+1;
 let count=0,used=new Set;for(let k=0;k<vs.length;k++){const p=m*m+11-vs[k];if(p<3)break;totals.tested++;
 if(pos.has(k)){if(axes.has(Math.abs(vs[k]-11)))throw Error("axis prime");wanted.add(p);totals.prime++;count++;totals.labels+=shifts.get(vs[k]).length}
 else if(div.has(k)){const q=div.get(k);if(!Number.isInteger(q)||q<=2000||q>=p||p%q)throw Error("proper divisor");totals.large++;used.add(k)}
 else{if(!small.some(q=>q<p&&p%q===0))throw Error("unproved residual");totals.small++}}
 if(used.size!==div.size||count!==pos.size)throw Error("record completeness");
 const indices=[new Set,new Set,new Set];for(const e of matching){const [vi,i,j]=e;if(!pos.has(vi)||i<2||j<2||fib[i]+fib[j]**2!==vs[vi])throw Error("label");for(let t=0;t<3;t++){if(indices[t].has(e[t]))throw Error("matching collision");indices[t].add(e[t])}}
 nMatch[matching.length]=(nMatch[matching.length]||0)+1;if(m!==43&&matching.length<6)throw Error("six witnesses");
 if(m===43){let largest=0;const alternatives=ids.flatMap(i=>shifts.get(vs[i]).map(([s,t])=>[i,s,t]));function visit(i,old){largest=Math.max(largest,old.length);for(let k=i;k<alternatives.length;k++){const e=alternatives[k];if(old.every(v=>v.every((x,j)=>x!==e[j])))visit(k+1,[...old,e])}}visit(0,[]);if(largest!==5)throw Error("optimum at 43")}}
const mm=read("lucas/manifest.json"),dag=mm.files.flatMap(o=>unpackLucas(fs.readFileSync(P.join(base,"lucas",o.file),"utf8")));
const replay=replayAll(dag,[...wanted]);if(JSON.stringify(replay)!==JSON.stringify(mm.receipt))throw Error("prime table target coverage");console.log(JSON.stringify({totals,prime_certificate:replay,distinct_prime_histogram:hist,matching_size:nMatch}));
