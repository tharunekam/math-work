import {readFileSync} from "node:fs";
function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function projectOneTwo(C,Xmax,unitCache=new Map){
 const c=BigInt(C),Hmax=4n*Xmax+3n;
 const ps=[...new Set([...factors(Number(C)-1),...factors(Number(C)-2)].map(q=>q[0]))];
 const cprimes=factors(Number(C)).map(z=>z[0]).filter(p=>p>2&&p<1000000);
 // Prime-power filters: for both factors, the same candidate kernel multiplies a square.
 const moduli=[16,27,25,7,11,13,17,19,23,29,31];
 const allowed=moduli.map(p=>{const cm=Number(c%BigInt(p)),sq=Array.from({length:p},(_,j)=>j*j%p);
   return Array.from({length:p},(_,d)=>{const s=new Set(sq.map(v=>v*d%p));for(let x=0;x<p;x++)if(s.has((1+cm*x)%p)&&s.has((1+x)*(1+2*x)%p))return true;return false;});});
 let ds=[1n];for(const p of ps){let k=ds.length;for(let i=0;i<k;i++)ds.push(ds[i]*BigInt(p));}
 function unit(D){
   const key=String(D);if(unitCache.has(key))return unitCache.get(key);
   const z=sqrt(D);let res=null;if(z*z!==D){let m=0n,d=1n,a=z,p0=0n,p1=1n,q0=1n,q1=0n;
     for(;;){const p=a*p1+p0,v=a*q1+q0;if(p>Hmax)break;if(p*p-D*v*v===1n){res=[p,v];break;}
       [p0,p1]=[p1,p];[q0,q1]=[q1,v];m=d*a-m;d=(D-m*m)/d;a=(z+m)/d;}
   }
   if(unitCache.size>30000)unitCache.clear();unitCache.set(key,res);return res;
 }
 let eligible=0,normRows=0,marks=new Set;
 for(const d of ds){
   if(moduli.some((p,j)=>!allowed[j][Number(d%BigInt(p))]))continue;
   if(cprimes.some(p=>power(Number(d%BigInt(p)),(p-1)/2,p)!==1))continue;
   eligible++;const D=d%2n===0n?d/2n:2n*d;if(D===1n)continue;const w=unit(D);if(!w)continue;
   let [H,V]=w;while(H<=Hmax){if(H>3n&&H%4n===3n){normRows++;const x=(H-3n)/4n,F=1n+c*x;if(F%d===0n){const y=sqrt(F/d);if(y*y===F/d){const M=F*(1n+x)*(1n+2n*x);if(sqrt(M)**2n===M)marks.add(String(x));}}}
    [H,V]=[w[0]*H+D*w[1]*V,w[0]*V+w[1]*H];}
 }
 return {c:String(C),classes:ds.length,eligible,normRows,marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
}

const ledger=JSON.parse(readFileSync(new URL("./one-two-interval-ledger.json",import.meta.url),"utf8"));
const histogram={},seen=new Set,cache=new Map;
for(const row of ledger.rows){if(seen.has(row.c))throw Error("duplicate coefficient");seen.add(row.c);const result=projectOneTwo(row.c,10n**120n,cache);if(JSON.stringify(row)!==JSON.stringify(result))throw Error("unit-orbit discrepancy at c="+row.c);const n=row.marks.length;histogram[n]=(histogram[n]||0)+1;}
if(seen.size!==1547||JSON.stringify(histogram)!==JSON.stringify(ledger.h))throw Error("histogram");console.log(JSON.stringify({curves:seen.size,histogram}));
