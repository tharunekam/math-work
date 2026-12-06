import {readFileSync} from 'node:fs';
function requireTrue(value, message) {
    if (!value) throw new Error(message);
}

function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
}

function fibPair(n) {
    if (n === 0) return [0n, 1n];
    const [a,b] = fibPair(Math.floor(n/2));
    const c = a*(2n*b-a);
    const d = a*a+b*b;
    return n%2 ? [d,c+d] : [c,d];
}

function smallPrimes(limit) {
    const composite = new Uint8Array(limit+1), primes = [];
    for (let p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push(p);
        for (let k=p*p; k<=limit; k+=p) composite[k]=1;
    }
    return primes;
}

function maximalConductors(weight) {
    const primes = smallPrimes(2*weight+1).filter(p=>p>2);
    const all = new Set();
    function extend(value, budget, i) {
        if (i === primes.length) {
            all.add(value);
            return;
        }
        const p = primes[i];
        for (let used=0; used<=budget; used+=(p-1)/2) {
            extend(value, budget-used, i+1);
            value *= p;
        }
    }
    extend(1, weight-1, 0);
    for (let v=1; v<=weight; ++v) extend(2**v, weight-v, 0);
    const sorted=[...all].sort((a,b)=>a-b);
    return sorted.filter(m=>!sorted.some(k=>k>m && k%m===0));
}


function fibonacciOrderGCD(n) {
 if(n%2)return n%3===0?2n:1n;
 const k=n/2,[a,b]=fibPair(k);
 return k%2===0?a:2n*b-a;
}
function spf(limit) {const a=new Uint32Array(limit+1);for(let i=2;i<=limit;i++)if(!a[i]){a[i]=i;if(i*i<=limit)for(let j=i*i;j<=limit;j+=i)if(!a[j])a[j]=i;}return a;}
function fibNMod(n,p) {if(!n)return[0,1];const [a,b]=fibNMod(Math.floor(n/2),p),c=(a*((2*b+p-a)%p))%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
function directCases(weight,hints) {const primes=smallPrimes(1000000),small=spf(2000004),periods=new Map();for(let p of primes){if(p===2){periods.set(p,3);continue;}if(p===5){periods.set(p,20);continue;}let n=p%5===1||p%5===4?p-1:2*(p+1),k=n,j=n;while(j>1){let q=small[j];while(j%q===0)j/=q;while(k%q===0){const [a,b]=fibNMod(k/q,p);if(a||b!==1)break;k/=q;}}const [a,b]=fibNMod(k,p);if(a||b!==1)throw Error('period');periods.set(p,k);}
 for(let p of hints) if(p<=1e6||p>1e12||primes.some(q=>q*q<=p&&p%q===0))throw Error('invalid hint');
 const cases={},M=maximalConductors(weight);let joint=1n;for(let m of M){let rem=fibonacciOrderGCD(6*m),ps=[];const C=[...periods].filter(([p,t])=>6*m%t===0).map(([p,t])=>p).concat(hints);
 for(let q of new Set(C)){const p=BigInt(q);if(rem%p===0n){if(q!==2)ps.push(q);while(rem%p===0n)rem/=p;}}
 let quota=0;for(let x=rem;x>=1000001n;x/=1000001n)quota++;
 cases[m]={rem:String(rem),ps:ps.sort((a,b)=>a-b),quota};}return {weight,cases,joint:String(joint),periods:[...periods]};}
function allParts(cases) {
  const loc=new Map(),order=new Map();
  function divs(n){const d=[];for(let i=1;i*i<=n;i++)if(n%i===0){d.push(i);if(i*i!==n)d.push(n/i);}return d.sort((a,b)=>a-b);}
  for(const [s,base] of Object.entries(cases))for(const d of divs(6*Number(s)))if(!loc.has(d))loc.set(d,base);
  const pieces={},members={},D=[...loc.keys()].sort((a,b)=>a-b);
  for(const d of D){let g=fibonacciOrderGCD(d);for(const q of [2,...loc.get(d).ps]){const p=BigInt(q);while(g%p===0n)g/=p;}
    for(const h of divs(d))if(h<d&&pieces[h]){const a=BigInt(pieces[h]);if(g%a!==0n)throw Error("nonlifting "+d+" "+h);g/=a;}
    if(g!==1n)pieces[d]=String(g);
  }
  for(const [k,v] of Object.entries(cases)){const ds=divs(6*Number(k)).filter(d=>pieces[d]),x=ds.reduce((a,d)=>a*BigInt(pieces[d]),1n);if(x!==BigInt(v.rem))throw Error("product");members[k]=ds;}
  const joint=Object.values(pieces).reduce((x,g)=>x*BigInt(g),1n);
  return {pieces,members,joint:String(joint)};
}
function inverse(a,b) {
 let x=1,y=0,m=b;while(b){let t=Math.floor(a/b);[a,b]=[b,a-t*b];[x,y]=[y,x-t*y];}if(a!==1)throw Error("nonunit");return ((x%m)+m)%m;
}
function quota(x,L){let h=0;for(let n=x;n>=L;n/=L)h++;return h;}
function trial(d,H,small){
 const cut=H<1000002000001n?1e6:Math.min(1e12,1e6+500000*d);
 let rem=H,checked=0,isolated=[];
 if(cut>1e6)for(const [step,a] of [[d,1],[d/(d%2?1:2),-1]]){
  const lo=Math.floor((1e6-a)/step)+1,hi=Math.floor((cut-a)/step),N=hi-lo+1;
  if(N<=0)continue;
  const flags=new Uint8Array(N);
  for(const p of small){if(p*p>cut)break;if(step%p===0)continue;let v=((-a*inverse(step%p,p)-lo)%p+p)%p;for(let j=v;j<N;j+=p)flags[j]=1;}
  let batch=[],prod=1n;
  function drain(){
    if(!batch.length)return;
    let local=rem%prod;
    for(const x of batch){const q=BigInt(x);checked++;if(local%q!==0n)continue;if(rem%q!==0n)continue;isolated.push(x);while(rem%q===0n)rem/=q;}
    batch=[];prod=1n;
  }
  for(let i=0;i<N&&rem>1n;i++)if(!flags[i]){let p=(lo+i)*step+a;batch.push(p);prod*=BigInt(p);if(batch.length===80)drain();}
  drain();
 }
 const bound=BigInt(cut)+1n,out={period:d,cutoff:cut,factors:isolated,quota:isolated.length+quota(rem,bound),checked};
 if(rem>1n && rem<bound*bound)out.remaining_prime=String(rem);
 return out;
}


function groupExtract(q,recognized,lib){
 const primes=lib.smallPrimes(1000000),out=[];
 for(const exponent of [2,3])for(const mul of [2,4,6,12]){
 const T=mul*(q**exponent);let C=lib.fibonacciOrderGCD(T);
 for(let r=1;r<T;r++)if(T%r===0){const Y=lib.fibonacciOrderGCD(r);for(let g=lib.gcd(C,Y);g>1n;g=lib.gcd(C,Y))C/=g;}
 const primitive=String(C),known=[];
 function strip(k){const p=BigInt(k);if(C%p!==0n)return;known.push(String(k));while(C%p===0n)C/=p;}
 for(const p of primes)strip(p);for(const [key,t] of Object.entries(recognized))if(t===T)strip(key);
 const trial=lib.trial(T,C,primes);for(const p of trial.factors)strip(p);if(trial.remaining_prime)strip(trial.remaining_prime);
 let slots=0;const B=BigInt(trial.cutoff)+1n;for(let a=C;a>=B;a/=B)slots++;
 out.push({T,known:[...new Set(known)],cofactor:String(C),cutoff:trial.cutoff,slots,checked:trial.checked,primitive});}return out;}
const p=JSON.parse(readFileSync(new URL('./weight12-small-windows/recognized-true-periods.json',import.meta.url),'utf8'));
console.log(JSON.stringify(groupExtract(Number(process.argv[2]),p,{fibonacciOrderGCD,smallPrimes,trial,gcd}),null,2));
