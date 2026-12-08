function independentReplay(r){
 const A=(x,s)=>{if(!x)throw Error(s)},abs=x=>x<0n?-x:x,mod=(x,p)=>(x%p+p)%p,mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],norm=z=>z[0]*z[0]+z[1]*z[1],dot=(a,b)=>a[0]*b[0]+a[1]*b[1],prod=a=>a.reduce((x,y)=>x*y,1n),gm=a=>a.reduce(mul,[1n,0n]);
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function pow(a,e,p){let x=1n;while(e){if(e&1n)x=x*a%p;a=a*a%p;e>>=1n}return x}
 const P=BigInt(r.P),q=BigInt(r.q),Q=q/P,C=r.C.map(BigInt),F=[r.piP,...r.W,...r.V.flat(),...r.J,r.w0].map(x=>x.map(BigInt)),ps=F.map(norm);
 A(prod(ps)===q&&new Set(ps.map(String)).size===ps.length,"squarefree factors");
 // Independently build exact Lucas primality certificates. MR is only used to guide factor search;
 // the certificates are recursively checked by the Lucas criterion, not accepted on MR alone.
 const cert={};function probable(n){if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n]){if(n===p)return true;if(n%p===0n)return false}let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++}for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(a>=n)continue;let v=pow(a,d,n);if(v===1n||v===n-1n)continue;let ok=false;for(let i=1;i<s;i++){v=v*v%n;if(v===n-1n){ok=true;break}}if(!ok)return false}return true}
 function split(n){for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n])if(n%p===0n)return p;for(let c=1n;c<100n;c++){let x=2n,y=2n,d=1n;const f=z=>(z*z+c)%n;for(let i=0;i<300000&&d===1n;i++){x=f(x);y=f(f(y));d=gcd(x-y,n)}if(d>1n&&d<n)return d}throw Error("factor split")}
 function factors(n){if(n===1n)return[];if(probable(n))return[n];const d=split(n);return [...factors(d),...factors(n/d)]}
 function certify(n){const k=String(n);if(cert[k])return;if(n===2n){cert[k]={f:[],a:"1"};return}const f=factors(n-1n).sort((a,b)=>a<b?-1:a>b?1:0);A(prod(f)===n-1n,"full n-1 factorization");for(const p of new Set(f))certify(p);let a=2n;for(;a<n;a++)if(pow(a,n-1n,n)===1n&&[...new Set(f)].every(p=>gcd(pow(a,(n-1n)/p,n)-1n,n)===1n))break;A(a<n,"Lucas witness");cert[k]={f:f.map(String),a:String(a)}}
 function verify(n,seen){if(seen.has(String(n)))return;const z=cert[String(n)];A(!!z,"certificate node");if(n===2n){A(z.f.length===0,"base");seen.add("2");return}const f=z.f.map(BigInt),a=BigInt(z.a);A(n>2n&&f.every(p=>p<n)&&prod(f)===n-1n,"recursive factorization");for(const p of new Set(f))verify(p,seen);A(pow(a,n-1n,n)===1n&&[...new Set(f)].every(p=>gcd(pow(a,(n-1n)/p,n)-1n,n)===1n),"Lucas criterion");seen.add(String(n))}
 const seen=new Set();for(const p of ps){certify(p);verify(p,seen)}
 // Enumerate words by choosing subsets of four slots. Construct actual coordinates solely
 // by nearest representatives q C modulo L^2, not the forward radius/rotation formula.
 function round(x,d){const t=x/d,e=x%d;return t+(2n*e>d?1n:2n*e< -d?-1n:0n)}
 function gdiv(z,w){const n=norm(w),t=mul(z,conj(w));return t.every(x=>x%n===0n)}
 function point(S,miss){const L=gm(F.map((w,k)=>S[k]===0?[ps[k],0n]:S[k]===1?w:conj(w))),L2=mul(L,L),target=C.map(x=>q*x),den=norm(L2),t=mul(target,conj(L2)).map(x=>round(x,den)),z=target.map((x,i)=>x-mul(L2,t)[i]);A(norm(z)>0n,"nonzero");return {z,S,miss,norm:norm(z)}}
 const pts=[point([1,...Array(F.length-1).fill(0)],-2)];A(pts[0].z.map(String).join(",")===r.a.join(","),"central point");
 const masks=Array.from({length:16},(_,i)=>Array.from({length:4},(_,j)=>(i>>j)&1?1:-1));
 let shells=[];
 for(let miss=-1;miss<3;miss++){const before=pts.length;
  for(let j=0;j<3;j++){if(miss>=0&&miss!==j)continue;for(const s of [-1,1]){const t=[0,0,0];t[j]=s;const opts=t.map((v,k)=>masks.filter(m=>m.filter(x=>x===1).length===2-v*(k===miss?1:2)));
    for(const x of opts[0])for(const y of opts[1])for(const z of opts[2])pts.push(point([-1,...t,...x,...y,...z,...[0,1,2].map(k=>miss===k?-1:1),1],miss));
  }}shells.push(pts.length-before)}
 A(JSON.stringify(shells)===JSON.stringify(r.shells.map(x=>x.count)),"shell cardinalities");
 let strict=0,maxHeight=0n;
 for(const p of pts){if(p.norm>maxHeight)maxHeight=p.norm;A(p.norm*P*P<=q*q*BigInt(r.maxHeightNum)**2n,"height");for(let k=0;k<ps.length;k++){const plus=gdiv(p.z,F[k]),minus=gdiv(p.z,conj(F[k]));A(plus===(p.S[k]>=0)&&minus===(p.S[k]<=0),"strict retained factors");strict++}
  if(p.miss!==-2){const M=p.miss<0?1105n:1105n/ps[p.miss+1],d=p.norm+pts[0].norm-2n*dot(p.z,pts[0].z);A(d===(Q*M)**2n,"independent shell radius")}
 }
 A(maxHeight===BigInt(r.maxHeight)&&strict===r.strictChecks&&new Set(pts.map(p=>p.z.join(","))).size===pts.length,"pool readback");
 let seed=BigInt(r.partitionSeed);const order=Array.from({length:pts.length-1},(_,i)=>i+1);for(let i=order.length-1;i>0;i--){seed=(seed*6364136223846793005n+1442695040888963407n)%(1n<<64n);const j=Number(seed%BigInt(i+1));const k=order[i];order[i]=order[j];order[j]=k}
 const left=[0],right=[];for(let i=0;i<order.length-1;i++){if(i%2)left.push(order[i]);else right.push(order[i])}
 const results=[];
 for(const old of r.results){const n=old.n,Aids=left.slice(0,n),Bids=right.slice(0,n),K=new Set(),rows=Array.from({length:2*n},()=>new Map());let G=0n,checks=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){const a=pts[Aids[i]],b=pts[Bids[j]],d=a.norm+b.norm-2n*dot(a.z,b.z);A(d>0n,"complete pair disjoint");K.add(d);G=gcd(G,d);for(const [k,l] of [[i,Bids[j]],[n+j,Aids[i]]]){if(!rows[k].has(d))rows[k].set(d,[]);rows[k].get(d).push(l)}checks++}
  let uniquePins=0,maxMultiplicity=0,collisionCount=0,primeSquareChecks=0,central=[];
  for(let i=0;i<2*n;i++){let max=0;const pin=pts[i<n?Aids[i]:Bids[i-n]];for(const [d,l] of rows[i]){max=Math.max(max,l.length);if(i===0)central.push(l.length);
   for(let j=0;j<l.length;j++)for(let k=j+1;k<l.length;k++){const b=pts[l[j]],c=pts[l[k]],dx=b.z[0]-c.z[0],dy=b.z[1]-c.z[1];for(let h=0;h<ps.length;h++)if(d%ps[h]!==0n){const p2=ps[h]**2n;A(dx%p2===0n&&dy%p2===0n,"amplified rational p^2 coordinate divisibility");primeSquareChecks++}
    A(b.S.some((s,h)=>s*c.S[h]===-1&&pin.S[h]===0),"localized opposite conflict");collisionCount++}
   }if(max===1)uniquePins++;maxMultiplicity=Math.max(maxMultiplicity,max)}
  A(K.size===old.K&&G.toString()===old.G&&uniquePins===old.uniquePins&&maxMultiplicity===old.maxMultiplicity&&collisionCount===old.collisions,"exact mixed palette and collisions readback");
  A(JSON.stringify(central.sort((a,b)=>a-b))===JSON.stringify(old.centralFibers.map(x=>x.m).sort((a,b)=>a-b)),"central fibers");
  results.push({n,K:K.size,G:String(G),completePairs:checks,uniquePins,maxMultiplicity,collisionCount,primeSquareChecks});
 }
 return {kind:"independent exact nearest-coset reconstruction, dot-product palette recount, and recursive Lucas primality certificates; research only",points:pts.length,strictChecks:strict,primeCertificateNodes:seen.size,certificates:cert,results};
}
const fs=require('fs');console.log(JSON.stringify(independentReplay(JSON.parse(fs.readFileSync(process.argv[2]||'multi-shell.json','utf8'))),null,2));
