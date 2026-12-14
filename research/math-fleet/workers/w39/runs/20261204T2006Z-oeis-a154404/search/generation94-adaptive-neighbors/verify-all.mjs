import {readFileSync} from 'node:fs';
function verifyPacket(data,targets,expected){
 const assert=(condition,message)=>{if(!condition)throw Error(message)};
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a};
 const pow=(a,e,m)=>{let r=1n;for(a%=m;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r};
 const fib=k=>{if(k===0)return [0n,1n];const [a,b]=fib(k>>1),c=a*(2n*b-a),d=a*a+b*b;return k&1?[d,c+d]:[c,d]};
 function catalan(t){let b=1n;for(let k=1n;k<=BigInt(t);k++){const v=b*(BigInt(t)+k);assert(v%k===0n,"binomial divisibility");b=v/k}assert(b%(BigInt(t)+1n)===0n,"Catalan divisibility");return b/(BigInt(t)+1n)}
 const sieve=Array(4094).fill(true);sieve[0]=sieve[1]=false;for(let i=2;i*i<sieve.length;i++)if(sieve[i])for(let j=i*i;j<sieve.length;j+=i)sieve[j]=false;
 const primes=sieve.flatMap((p,i)=>p?[BigInt(i)]:[]),bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
 const used=new Set(["2"]),usedComp=new Set();
 function prove(p){
  const key=String(p);if(used.has(key))return;
  assert(p>2n&&p%2n===1n&&Object.hasOwn(data.nodes,key),"missing Lucas node "+p);
  const [rawA,factors]=data.nodes[key],a=BigInt(rawA);assert(Number.isSafeInteger(rawA)&&1n<a&&a<p,"invalid Lucas base");
  let prod=1n;const qs=new Set();
  for(const [rawQ,e] of factors){const q=BigInt(rawQ);assert(Number.isSafeInteger(rawQ)&&2n<=q&&q<p&&Number.isInteger(e)&&e>=1&&!qs.has(String(q)),"invalid Lucas factor");qs.add(String(q));prod*=q**BigInt(e);prove(q)}
  assert(prod===p-1n&&pow(a,p-1n,p)===1n,"Lucas product/congruence");
  for(const keyq of qs)assert(gcd(pow(a,(p-1n)/BigInt(keyq),p)-1n,p)===1n,"Lucas gcd");
  used.add(key);
 }
 const rows=[];
 for(const nstr of targets){
  const n=BigInt(nstr);const fs=[],cs=[];
  for(let s=2;;s++){const x=fib(s)[0];if(x+4n>n)break;fs.push([s,x])}
  for(let t=1;;t++){const x=catalan(t);if(x+4n>n)break;cs.push([t,x])}
  const residuals=new Map();
  for(const [s,a] of fs)for(const [t,b] of cs){const p=n-a-b;if(p>=3n){const k=String(p);if(!residuals.has(k))residuals.set(k,[]);residuals.get(k).push([s,t])}}
  const tally={even:0,divisor:0,fermat:0,extra_divisor:0,prime:0},winners=[];
  let indexed=0,pairs=0;
  for(const [k,inds] of residuals){const p=BigInt(k);pairs+=inds.length;let cls;
   if(p%2n===0n)cls="even";
   else if(primes.some(q=>q<p&&p%q===0n))cls="divisor";
   else if(bases.some(a=>a<p&&pow(a,p-1n,p)!==1n))cls="fermat";
   else if(Object.hasOwn(data.composite,k)){const d=BigInt(data.composite[k]);assert(Number.isSafeInteger(data.composite[k])&&1n<d&&d<p&&p%d===0n,"bad divisor");usedComp.add(k);cls="extra_divisor"}
   else{prove(p);cls="prime";indexed+=inds.length;for(const [s,t] of inds)winners.push({p:k,s,t})}
   tally[cls]++;
  }
  assert(indexed===expected,"registered indexed count mismatch "+n);
  rows.push({n:nstr,pairs,distinct:residuals.size,indexed,tally,winners});
 }
 assert(used.size-1===Object.keys(data.nodes).length&&usedComp.size===Object.keys(data.composite).length,"unused certificate nodes");
 return {rows,nonbaseLucasNodes:used.size-1,extraDivisors:usedComp.size};
}
const inputs=[["../generation94-lift-ranking/lucas.json",["2305715713784847"],5],["../generation94-lift-tail/lucas.json",["2195845545585055","2243563418681575","2293702344549463"],8],["./lucas.json",["2227040415665275"],6]];
console.log(JSON.stringify(inputs.map(([packet,ns,expected])=>({packet,...verifyPacket(JSON.parse(readFileSync(new URL(packet,import.meta.url),'utf8')),ns,expected)})),null,2));
