import {readFileSync} from 'node:fs';
function verify(data,targets,expected){
 const chk=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a};
 const modpow=(a,e,m)=>{let r=1n;for(a%=m;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r};
 function fib(k){if(!k)return [0n,1n];const [a,b]=fib(k>>1),c=a*(2n*b-a),d=a*a+b*b;return k&1?[d,c+d]:[c,d]}
 function catalan(t){let b=1n;for(let k=1n;k<=BigInt(t);k++){let v=b*(BigInt(t)+k);chk(v%k===0n,"binomial");b=v/k}chk(b%(BigInt(t)+1n)===0n,"Catalan");return b/(BigInt(t)+1n)}
 const sieve=Array(4094).fill(true);sieve[0]=sieve[1]=false;for(let i=2;i*i<sieve.length;i++)if(sieve[i])for(let j=i*i;j<sieve.length;j+=i)sieve[j]=false;
 const ps=sieve.flatMap((p,i)=>p?[BigInt(i)]:[]),bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
 const used=new Set(["2"]),usedComp=new Set();
 function prove(p){const key=String(p);if(used.has(key))return;chk(p>2n&&p%2n===1n&&Object.hasOwn(data.nodes,key),"missing prime node");const [rawA,factors]=data.nodes[key],a=BigInt(rawA);chk(Number.isSafeInteger(rawA)&&1n<a&&a<p,"base");let product=1n;const seen=new Set();for(const [rawQ,e] of factors){const q=BigInt(rawQ);chk(Number.isSafeInteger(rawQ)&&2n<=q&&q<p&&Number.isInteger(e)&&e>=1&&!seen.has(String(q)),"factor");seen.add(String(q));product*=q**BigInt(e);prove(q)}chk(product===p-1n&&modpow(a,p-1n,p)===1n,"Lucas");for(const q of seen)chk(gcd(modpow(a,(p-1n)/BigInt(q),p)-1n,p)===1n,"gcd");used.add(key)}
 const results=[];
 for(const n of targets){
 const f=[],c=[];for(let s=2;;s++){let x=fib(s)[0];if(x+4n>n)break;f.push([s,x])}for(let t=1;;t++){let x=catalan(t);if(x+4n>n)break;c.push([t,x])}
 const residuals=new Map();for(const [s,a] of f)for(const[t,b]of c){let p=n-a-b;if(p>=3n){let k=String(p);if(!residuals.has(k))residuals.set(k,[]);residuals.get(k).push([s,t])}}
 const tally={even:0,divisor:0,fermat:0,extra_divisor:0,prime:0},winners=[];let pairs=0,indexed=0;
 for(const [k,inds]of residuals){const p=BigInt(k);pairs+=inds.length;let cls;if(p%2n===0n)cls="even";else if(ps.some(q=>q<p&&p%q===0n))cls="divisor";else if(bases.some(a=>a<p&&modpow(a,p-1n,p)!==1n))cls="fermat";else if(Object.hasOwn(data.composite,k)){let d=BigInt(data.composite[k]);chk(Number.isSafeInteger(data.composite[k])&&1n<d&&d<p&&p%d===0n,"composite");usedComp.add(k);cls="extra_divisor"}else{prove(p);cls="prime";indexed+=inds.length;for(const[s,t]of inds)winners.push({p:k,s,t})}tally[cls]++}
 chk(indexed===expected,"count");results.push({n:String(n),pairs,distinct:residuals.size,indexed,tally,winners});
 }
 chk(used.size-1===Object.keys(data.nodes).length&&usedComp.size===Object.keys(data.composite).length,"nodes");
 return {results,nonbaseLucasNodes:used.size-1,extraDivisors:usedComp.size}
}
console.log(JSON.stringify(verify(JSON.parse(readFileSync(new URL('./lucas.json',import.meta.url),'utf8')),[2209035187457935n,2248152040244905n],6),null,2));
