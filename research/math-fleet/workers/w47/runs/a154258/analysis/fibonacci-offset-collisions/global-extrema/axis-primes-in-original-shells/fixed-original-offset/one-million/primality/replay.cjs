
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
if(require.main===module){
 const fs=require('node:fs'),P=require('node:path'),dir=__dirname,meta=JSON.parse(fs.readFileSync(P.join(dir,'manifest.json'),'utf8'));
 const rows=meta.files.flatMap(x=>unpackLucas(fs.readFileSync(P.join(dir,x.file),'utf8')));
 let wanted=new Set,seen=new Set,rootList=enumerateSmallPrimes(1000000).filter(p=>p>=23),fib=[0,1];while(fib.at(-1)<3e12)fib.push(fib.at(-1)+fib.at(-2));
 for(let k=0;k<10;k++)for(const r of JSON.parse(fs.readFileSync(P.join(dir,'..','witnesses-'+String(k).padStart(2,'0')+'.json'),'utf8'))){
  const m=r[0];if(seen.has(m))throw Error('duplicate original');seen.add(m);let p;
  if(r[1]){const v=r[2];p=m*m+11-v;if(v===11)throw Error('central');
    if(![5,7,9,35,65].includes(v)&&!fib.some((f,i)=>i>=2&&i%3===0&&v===f+9)&&!fib.some((f,i)=>i>=2&&i%3!==0&&v===f*f+2))throw Error('axis');
  }else{p=r[2];const [s,t]=r.slice(3);if(s<2||t<2||!(fib[s]%2||fib[t]%2)||p+fib[s]+fib[t]**2!==m*m+11)throw Error('alternative')}
  if(p<3||p%2!==1||p===m*m)throw Error('prime range');wanted.add(p);wanted.add(m)
 }
 if(seen.size!==rootList.length||rootList.some(m=>!seen.has(m)))throw Error('root coverage');
 const receipt=replayAll(rows,[...wanted]);if(JSON.stringify(receipt)!==JSON.stringify(meta.receipt))throw Error('certificate totals');console.log(JSON.stringify(receipt));
}
