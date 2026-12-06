function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;
function twoConstantSeeds(low,high,digits){
 const cap=10n**BigInt(digits),list=primes(high+2),cache=new Map;let powers=0,classes=0,fields=0,steps=0;const found=[];
 function negUnit(d){if(cache.has(d))return cache.get(d);fields++;const rt=Math.floor(Math.sqrt(d)),D=BigInt(d);let u=0,q=1,a=rt,P0=0n,P1=1n,Q0=1n,Q1=0n,unit=null,j=0;
  for(;;){const P=BigInt(a)*P1+P0,Q=BigInt(a)*Q1+Q0;steps++;if(P>cap)break;
   u=q*a-u;q=(d-u*u)/q;if(!Number.isInteger(q))throw Error("quadratic continued fraction");
   if(q===1&&u===rt){const norm=P*P-D*Q*Q;if(norm!==(j%2===0?-1n:1n))throw Error("period norm");if(norm===-1n)unit=P;break;}
   a=Math.floor((rt+u)/q);[P0,P1]=[P1,P];[Q0,Q1]=[Q1,Q];j++;}
  if(cache.size>35000)cache.clear();cache.set(d,unit);return unit;}
 for(let u=low;u<=high;u++){let z=u*u+1,e=1,ps=[];
  for(const p of list){if(p*p>z)break;if(p%4===3||z%p)continue;let odd=0;do{z/=p;odd^=1;}while(z%p===0);ps.push(p);if(odd)e*=p;}if(z>1){ps.push(z);e*=z;}
  const ds=[1];for(const p of ps){const n=ds.length;for(let j=0;j<n;j++)ds.push(ds[j]*p);}
  for(const d of ds){classes++;const g=gcd(e,d),K=(e/g)*(d/g);if(K===1)continue;const v0=negUnit(K);if(v0===null)continue;const trace=4n*v0*v0+2n;let prev=-v0,v=v0;
   while(v<=cap){if(v>BigInt(u)){powers++;const G=1n+BigInt(u)*v,D=BigInt(d);if(G%D===0n){const w=sqrt(G/D);if(w*w*D===G){const y=(1n+BigInt(u)**2n)*(1n+v*v)*G,root=sqrt(y);if(root*root!==y)throw Error("false product");found.push({u,v:String(v),e,d,f:K,root:String(root)});}}}
    [prev,v]=[v,trace*v-prev];}
  }
 }return {low,high,digits,classes,fields,steps,powers,found};}
function controlNegative(limit,fieldLimit){const cap=BigInt(limit),cache=new Map;let fields=0,steps=0; function negUnit(d){if(cache.has(d))return cache.get(d);fields++;const rt=Math.floor(Math.sqrt(d)),D=BigInt(d);let u=0,q=1,a=rt,P0=0n,P1=1n,Q0=1n,Q1=0n,unit=null,j=0;
  for(;;){const P=BigInt(a)*P1+P0,Q=BigInt(a)*Q1+Q0;steps++;if(P>cap)break;
   u=q*a-u;q=(d-u*u)/q;if(!Number.isInteger(q))throw Error("quadratic continued fraction");
   if(q===1&&u===rt){const norm=P*P-D*Q*Q;if(norm!==(j%2===0?-1n:1n))throw Error("period norm");if(norm===-1n)unit=P;break;}
   a=Math.floor((rt+u)/q);[P0,P1]=[P1,P];[Q0,Q1]=[Q1,Q];j++;}
  if(cache.size>35000)cache.clear();cache.set(d,unit);return unit;}

const f=new Uint32Array(limit+1),p=primes(limit+1),by=new Map;for(let v=1;v<=limit;v++){let n=v*v+1,d=1;
 for(const q of p){if(q*q>n)break;if(q%4===3||n%q)continue;let odd=0;do{n/=q;odd^=1;}while(n%q===0);if(odd)d*=q;}if(n>1)d*=n;if(d<=fieldLimit){if(!by.has(d))by.set(d,[]);by.get(d).push(v);}}
let fieldCount=0,solutions=0;for(let k=2;k<=fieldLimit;k++){const ps=factors(k);if(ps.some(z=>z[1]!==1))continue;fieldCount++;const seen=[],x=negUnit(k);if(x!==null){const tr=4n*x*x+2n;let a=-x,b=x;while(b<=cap){seen.push(Number(b));[a,b]=[b,tr*b-a];}}if(seen.join()!==(by.get(k)||[]).join())throw Error("negative Pell discrepancy "+k);solutions+=seen.length;}return {limit,fieldLimit,fieldCount,solutions};}
console.log(JSON.stringify(controlNegative(100000,5000)));
