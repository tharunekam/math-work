// Run: node three-exception-prime-power-traces.mjs 25 (or 27)
function powerCentered(q){
 const t=(q-1)/2, m=q===25?10:9,abs=a=>a<0n?-a:a,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a)},mod=(a,p)=>((a%p)+p)%p;
 function pm(a,n,p){let v=1n;for(a=mod(a,p);n;n>>=1n,a=a*a%p)if(n&1n)v=v*a%p;return v}
 function sub(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)-(b[i]??0n))}
 function mul(a,b){const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
 const D=[[2n],[0n,1n]];for(let i=2;i<=t;i++)D.push(sub([0n,...D[i-1]],D[i-2]));
 const f=Array(m+1).fill(0n);f[0]++;for(const i of (q===25?[5,10]:[9]))for(let j=0;j<D[i].length;j++)f[j]+=D[i][j];if(f[m]!==1n)throw Error('cyclotomic polynomial');
 function reduce(poly){const a=poly.slice();for(let j=a.length-1;j>=m;j--){const v=a[j];for(let i=0;i<=m;i++)a[j-m+i]-=v*f[i]}return Array.from({length:m},(_,i)=>a[i]??0n)}
 function norm(poly){const a=[];for(let j=0;j<m;j++)a.push(reduce([...Array(j).fill(0n),...poly]));let prev=1n;for(let k=0;k<m-1;k++){if(a[k][k]===0n){const z=a.findIndex((r,j)=>j>k&&r[k]!==0n);if(z===-1)return 0n;[a[z],a[k]]=[a[k],a[z]]}
  for(let i=k+1;i<m;i++)for(let j=k+1;j<m;j++){const x=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(x%prev!==0n)throw Error('non-integral Bareiss step');a[i][j]=x/prev}prev=a[k][k]}return abs(a[m-1][m-1])}
 const differences=[];for(let i=0;i<=t;i++)for(let j=0;j<i;j++){const z=sub(D[i],D[j]);differences.push(reduce(mul(z,z)))}
 const ns=new Set;for(const A of differences)for(const B of differences){const n=norm(A.map((v,i)=>5n*v+B[i]));if(n<=0n)throw Error('characteristic-zero collision');ns.add(String(n))}
 function prob(n){if(n<2n)return false;for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n%a===0n)return n===a}
  let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}for(const a of [2n,3n,5n,7n,11n,13n,17n]){let v=pm(a,d,n),ok=v===1n||v===n-1n;
   for(let k=1;!ok&&k<s;k++){v=v*v%n;if(v===n-1n)ok=true}if(!ok)return false}return true}
 const factors=new Map;function fac(n){const a=factors.get(String(n));if(a)return a;if(n===1n)return [];if(prob(n)){factors.set(String(n),[n]);return [n]}
 let f=1n;for(const t of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n])if(n%t===0n){f=t;break}
 for(let c=1n;f===1n||f===n;c++){let x=2n,y=2n;f=1n;for(let i=0;f===1n&&i<100000;i++){x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;f=gcd(x-y,n)}}const ff=[...fac(f),...fac(n/f)].sort((x,y)=>x<y?-1:1);if(ff.reduce((a,b)=>a*b,1n)!==n)throw Error('bad factorization');factors.set(String(n),ff);return ff}
 const proofs=new Map([['2',{p:'2'}]]);function prove(p){if(proofs.has(String(p)))return;
 const fs=fac(p-1n),ds=[...new Set(fs.map(String))].map(BigInt);if(fs.reduce((a,b)=>a*b,1n)!==p-1n)throw Error('uncertified predecessor');
 const roots=[];for(const a of ds){prove(a);let u=2n;for(;u<p;u++)if(pm(u,p-1n,p)===1n&&gcd(pm(u,(p-1n)/a,p)-1n,p)===1n)break;if(u===p)throw Error('invalid probable prime');roots.push(String(u))}
 proofs.set(String(p),{p:String(p),predecessor:fs.map(String),witnesses:roots})}
 const candidates=new Set,products=[];for(const n of [...ns].map(BigInt).sort((a,b)=>a<b?-1:1)){const fs=fac(n);if(fs.reduce((a,b)=>a*b,1n)!==n)throw Error('bad norm factors');for(const p of fs){prove(p);if(p>5n&&p!==BigInt(q)&&(p%BigInt(q)===1n||p%BigInt(q)===BigInt(q-1)))candidates.add(String(p))}products.push([String(n),fs.map(String)])}
 function luc(t,e,p){let x=2n,y=t;for(const b of e.toString(2)){const z=mod(x*y-t,p);if(b==='0'){x=mod(x*x-2n,p);y=z}else{y=mod(y*y-2n,p);x=z}}return x}
 function sqrt(a,p){a=mod(a,p);if(pm(a,(p-1n)/2n,p)!==1n)return null;let t=p-1n,s=0;while(!(t&1n)){t>>=1n;s++}let z=2n;while(pm(z,(p-1n)/2n,p)===1n)z++;let c=pm(z,t,p),r=pm(a,(t+1n)/2n,p),v=pm(a,t,p);
  while(v!==1n){let i=0,x=v;while(x!==1n&&i<s){i++;x=x*x%p}if(i>=s)throw Error('square root');const w=pm(c,1n<<BigInt(s-i-1),p);r=r*w%p;c=w*w%p;v=v*c%p;s=i}if(r*r%p!==a)throw Error('root verification');return r}
 const rows=[];for(const p of [...candidates].map(BigInt).sort((a,b)=>a<b?-1:1)){const lambda=sqrt(-5n,p);if(lambda===null)continue;const Q=BigInt(q),e=(p%Q===1n?p-1n:p+1n)/Q;
 let z=null;for(let t=0n;t<p;t++){const y=luc(t,e,p);if(y!==2n&&luc(y,Q/(q===25?5n:3n),p)!==2n&&luc(y,Q,p)===2n){z=y;break}}if(z===null)throw Error('missing trace generator');
 const v=[2n,z];for(let j=2;j<q;j++)v.push(mod(z*v[j-1]-v[j-2],p));if(new Set(v.map(String)).size!==t+1)throw Error('wrong orbit');
 const peaks=[];for(const l of [lambda,p-lambda]){const C=new Map;for(const a of v)for(const b of v){const x=String((l*a+b)%p);C.set(x,(C.get(x)??0)+1)}peaks.push(Math.max(...C.values()))}
 rows.push({p:String(p),trace:String(z),root_minus_five:String(lambda),peaks})}
 return {q,real_cyclotomic:f.map(String),norms:products,prime_certificates:[...proofs.values()],exceptional_fields:rows,uncollided:4,maximum_double_center:Math.max(4,...rows.flatMap(r=>r.peaks)),any_coset_maximum:Math.max(q,4,...rows.flatMap(r=>r.peaks))};
}

const q=Number(process.argv[2]);if(q!==25&&q!==27)throw Error('supported orders: 25, 27'); console.log(JSON.stringify(powerCentered(q)));
