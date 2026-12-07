function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function dihedralStrips(U,T,gapFloor){
 const unique=new Map();let presentations=0,sameSign=0;const verify=[];
 for(let u=2;u<=U;u++)for(let v=1;v<u;v++){if(gcdNumber(u,v)!==1)continue;
  for(let x=0;x<=T;x++)for(let y=0;y<=T;y++){if(gcdNumber(x,y)!==1)continue;presentations++;
   const H=x*x+3*y*y,P=[2*x*x-6*y*y,-x*x-6*x*y+3*y*y,-x*x+6*x*y+3*y*y];
   const prs=[];for(const p of P){let b=u**4*H+u*v**3*p,a=v**4*H+u**3*v*p;if(!Number.isSafeInteger(b)||!Number.isSafeInteger(a))throw Error("large initial coefficients");
    if(b<0&&a<0)[a,b]=[-b,-a];if(a<=0||b<=a)continue;prs.push([a,b]);}
   if(prs.length<3)continue;sameSign++;prs.sort((a,b)=>a[0]-b[0]);
   const r=[...prs.map(q=>q[0]),...prs.map(q=>q[1])];if(new Set(r).size!==6)continue;const g=r.reduce(gcdNumber),s=r.map(t=>t/g);
   const diff=BigInt(s[3])**3n-BigInt(s[0])**3n;if(diff<=gapFloor)continue;
   const id=s.join(",");if(unique.has(id))continue;
   for(let j=1;j<3;j++)if(BigInt(s[j+3])**3n-BigInt(s[j])**3n!==diff)throw Error("polynomial identity failed");
   unique.set(id,s);if(verify.length<3)verify.push({u,v,x,y,s,delta:String(diff)});
  }
 }return {U,T,min_horizontal_gap_exclusive:String(gapFloor),presentations,sameSign,seeds:[...unique.values()],examples:verify};
}function mwSieve(edges,K,axes,first,last){
 const primes=primeList(997).filter(p=>p%3===1), fields=primes.map(p=>{
  const inv=new Int32Array(p),cube=new Int32Array(p),isCube=new Uint8Array(p);inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=p-(Math.floor(p/i)*inv[p%i])%p;
  for(let i=0;i<p;i++){cube[i]=i**3%p;isCube[cube[i]]=1;}return {p,inv,cube,isCube};
 });
 const width=2*K+1,whole=width*width,acc={first,last,K,axes,strip_axes:0,coefficient_vectors:0,modular_survivors:0,extra_survivors:0,old_generators:0,exact_extra:0,extra_positive_columns:0,identities:0,repeated_known:0,other:[],witnesses:[],max_primes_examined:0};
 for(let si=first;si<last;si++)for(const axis of axes){
  const s=edges[si], ids=axis===0?[0,1,2]:axis===1?[0,2,1]:[1,2,0];
  const [a,b,c,d,e,f]=[...ids.map(i=>s[i]),...ids.map(i=>s[i+3])];
  const D=BigInt(b)**3n-BigInt(a)**3n,E=BigInt(c)**3n-BigInt(a)**3n;
  if(D!==BigInt(e)**3n-BigInt(d)**3n||E!==BigInt(f)**3n-BigInt(d)**3n)throw Error("bad seed");
  let live=Array.from({length:whole},(_,j)=>j).filter(j=>{const i=Math.floor(j/width)-K,n=j%width-K;return !(i===0&&n===0||i===1&&n===0||i===0&&n===1);});
  acc.strip_axes++;acc.coefficient_vectors+=whole;acc.identities++;acc.old_generators+=2;let count=0;
  for(const field of fields){
   if(!live.length)break;
   const {p,inv,cube,isCube}=field,dd=Number(D%BigInt(p)),ee=Number((E%BigInt(p)+BigInt(p))%BigInt(p));
   if(!dd||!ee||dd===ee)continue;
   const mod=v=>{const r=v%p;return r<0?r+p:r;};
   const map=(x,y)=>{let den=inv[mod(y-x)];if(!den)throw Error("bad reduction");return mod(12*dd*den)*p+mod(36*dd*mod(y+x)*den);};
   function add(U,V){if(U<0)return V;if(V<0)return U;
    const x=Math.floor(U/p),y=U%p,u=Math.floor(V/p),v=V%p;
    if(x===u&&mod(y+v)===0)return -1;
    const m=x===u?mod(3*x*x*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]);
    const z=mod(m*m-x-u);return z*p+mod(m*(x-z)-y);
   }
   function multiples(P){const arr=new Int32Array(width);arr[K]=-1;let v=-1;
    for(let j=1;j<=K;j++){v=add(v,P);arr[K+j]=v;arr[K-j]=v<0?-1:Math.floor(v/p)*p+mod(-(v%p));}return arr;
   }
   const A=multiples(map(a,b)),B=multiples(map(d,e));let good=0;
   for(const j of live){
    const point=add(A[Math.floor(j/width)],B[j%width]);let ok=point<0;
    if(!ok){const x=Math.floor(point/p);if(!x)ok=true;else{
     const y=point%p,U=mod((y-36*dd)*inv[mod(6*x)]);ok=!!isCube[(cube[U]+ee)%p];
    }}if(ok)live[good++]=j;
   }
   live.length=good;count++;
  }
  acc.max_primes_examined=Math.max(acc.max_primes_examined,count);
  acc.modular_survivors+=live.length+3;acc.extra_survivors+=live.length;
  const DB=BigInt(D),EB=BigInt(E),O=[1n,1n,0n];
  const norm=t=>{let g=t.reduce(gcdBig,0n);if(!g)throw Error("zero point");if((t[2]||t[0])<0n)g=-g;return t.map(v=>v/g);};
  const dot=(u,v,w)=>u[0]*v[0]*w[0]-u[1]*v[1]*w[1]+DB*u[2]*v[2]*w[2];
  const neg=u=>u[2]===0n?O:[-u[1],-u[0],u[2]];
  function plus(u,v){if(u[2]===0n)return v;if(v[2]===0n)return u;
   let w;if(u.every((e,j)=>e===v[j])){if(u.includes(0n))return neg(u);const t=norm([-(u[1]**2n),-(u[0]**2n),0n]),A=dot(t,t,t),B=3n*dot(u,t,t);w=u.map((h,i)=>A*h-B*t[i]);}
   else{const A=dot(u,u,v),B=dot(u,v,v);w=u.map((h,i)=>B*h-A*v[i]);}return neg(norm(w));
  }
  function mul(P,n){if(n<0)return mul(neg(P),-n);let t=O;while(n){if(n%2)t=plus(t,P);n=Math.floor(n/2);if(n)P=plus(P,P);}return t;}
  for(const j of live){const i=Math.floor(j/width)-K,n=j%width-K;
   const v=plus(mul([BigInt(a),BigInt(b),1n],i),mul([BigInt(d),BigInt(e),1n],n));if(dot(v,v,v)!==0n)throw Error("exact curve");
   acc.exact_extra++;const [x,y,q]=v;if(!q){acc.identities++;continue;}if(x<=0n||y<=0n)continue;
   const R=x**3n+EB*q**3n;if(R<=0n)continue;const z=rootFloor(R,3);if(z**3n!==R)continue;
   if((x===BigInt(a)*q&&y===BigInt(b)*q)||(x===BigInt(d)*q&&y===BigInt(e)*q)){acc.repeated_known++;continue;}
   acc.extra_positive_columns++;const vals=[x,y,z],ordered=[null,null,null];ids.forEach((k,j)=>ordered[k]=vals[j]);const hit={strip:s,axis,i,n,q:String(q),third:ordered.map(String)};
   if(new Set([...s.map(v=>BigInt(v)*q),...vals]).size===9)acc.witnesses.push(hit);else acc.other.push(hit);
  }
 }return acc;
}
// Every reported large prime is certified by complete factorization of n−1 and Lucas witnesses.
// The probable-prime test only chooses which factorization path to try.
function certifiedFactorizer(){
 const cache=new Map(),primes=primeList(1000).map(BigInt),stats={lucas_primes:0,rho_splits:0};
 function exp(a,n,p){let v=1n;for(a%=p;n;n>>=1n,a=a*a%p)if(n&1n)v=v*a%p;return v;}
 function probable(n){let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}for(const a of [2n,3n,5n,7n,11n,13n,17n]){
  if(a>=n)continue;let v=exp(a,d,n);if(v===1n||v===n-1n)continue;let ok=false;
  for(let j=1;j<s;j++){v=v*v%n;if(v===n-1n){ok=true;break;}}if(!ok)return false;
 }return true;}
 function cert(n){const parts=factor(n-1n);for(const [p] of parts){let passed=false;for(let a=2n;a<n;a++){
  if(exp(a,n-1n,n)!==1n)return false;if(gcdBig(exp(a,(n-1n)/p,n)-1n,n)===1n){passed=true;break;}
 }if(!passed)return false;}stats.lucas_primes++;return true;}
 function rho(n){for(let c=1n;c<=16n;c++){
  const step=x=>(x*x+c)%n;let x=2n,y=x,g=1n;
  for(let round=0;g===1n&&round<250000;){let t=1n,startX=x,startY=y;
   for(let i=0;i<32;i++){x=step(x);y=step(step(y));t=t*(x-y)%n;}round+=32;g=gcdBig(t,n);
   if(g===n){x=startX;y=startY;g=1n;for(let i=0;i<32&&g===1n;i++){x=step(x);y=step(step(y));g=gcdBig(x-y,n);}}
  }if(g>1n&&g<n){stats.rho_splits++;return g;}
 }for(let t=1001n;t*t<=n;t+=2n)if(n%t===0n)return t;throw Error('failed to split a presumed composite');}
 function factor(n){if(n<1n)throw Error("positive factors only");if(cache.has(n))return cache.get(n);const m=new Map();const insert=(p,e)=>m.set(p,(m.get(p)||0)+e);
  let r=n;for(const p of primes){if(p*p>r)break;if(r%p)continue;let j=0;do{r/=p;j++;}while(r%p===0n);insert(p,j);}
  if(r>1n){if(r<1000000n||probable(r)&&cert(r))insert(r,1);else{const k=rho(r);if(r%k||k<=1n||k>=r)throw Error("proper factor");for(const v of [k,r/k])for(const [p,e] of factor(v))insert(p,e);}}
  const out=[...m].sort((a,b)=>a[0]<b[0]?-1:1);if(out.reduce((a,[p,e])=>a*p**BigInt(e),1n)!==n)throw Error("factor product");cache.set(n,out);return out;
 }return {factor,stats};
}function certifiedClosure(edges,maxQ,normalize){
 const engine=certifiedFactorizer(),factor=n=>engine.factor(BigInt(n));
 const cubes=Array.from({length:maxQ+1},(_,q)=>BigInt(q)**3n),sq=Array.from({length:64},(_,i)=>Array.from({length:64},(_,j)=>j*j%64).includes(i));
 const summary={raw_input:edges.length,primitive_normalization:normalize,max_q:maxQ,strips:0,strip_denominators:0,divisors:0,positive_pairs:0,old_columns:0,nonold_positive:[],missing_old:0};
 const done=new Set();
 for(const edge of edges){
  let s=edge;if(normalize){const g=s.reduce(gcdNumber);s=s.map(v=>v/g);const id=s.join(",");if(done.has(id))continue;done.add(id);}
  const [a,b,c,d,e,f]=s,D=BigInt(b)**3n-BigInt(a)**3n,E=BigInt(c)**3n-BigInt(a)**3n;
  if(BigInt(e)**3n-BigInt(d)**3n!==D||BigInt(f)**3n-BigInt(d)**3n!==E)throw Error("non-strip");
  const ds=[...factor(b-a),...factor(BigInt(b)**2n+BigInt(a)*BigInt(b)+BigInt(a)**2n)];
  summary.strips++;
  for(let q=1;q<=maxQ;q++){
   summary.strip_denominators++;
   const fac=new Map();
   for(const [p,n] of ds)fac.set(p,(fac.get(p)||0)+n);
   for(const [p,n] of factor(q))fac.set(p,(fac.get(p)||0)+3*n);
   const G=BigInt(D)*cubes[q],F=BigInt(E)*cubes[q],cap=rootFloor(G-1n,3);
   const hs=[1n];
   for(const [p,n] of fac){
    const count=hs.length;
    for(let j=0;j<count;j++){let v=hs[j];for(let l=0;l<n;l++){v*=p;if(v>cap)break;hs.push(v);}}
   }
   let old=0;
   for(const h of hs){
    if(h>cap)continue;summary.divisors++;
    const H=BigInt(h),v=4n*(G/H)-H*H;
    if(v%3n)continue;const t=v/3n;
    if(!sq[Number(t%64n)])continue;
    const r=rootFloor(t,2);if(r*r!==t||r<=H||(r-H)%2n)continue;
    const x=(r-H)/2n,y=x+H;summary.positive_pairs++;
    if(y**3n-x**3n!==G)throw Error("first gap");
    const zc=x**3n+F,z=rootFloor(zc,3);if(z**3n!==zc)continue;
    if((x===BigInt(a*q)&&y===BigInt(b*q)&&z===BigInt(c*q))||(x===BigInt(d*q)&&y===BigInt(e*q)&&z===BigInt(f*q))){old++;continue;}
    const u=[x,y,z],Q=BigInt(q),uniq=new Set(s.map(v=>BigInt(v)*Q).concat(u)).size;
    summary.nonold_positive.push({s,q,roots:u.map(String),distinct:uniq,reduced:gcdBig(Q,u.reduce(gcdBig))===1n});
   }
   summary.old_columns+=old;if(old!==2)summary.missing_old++;
  }
 }
 return {...summary,certificates:engine.stats};
}

const b=dihedralStrips(24,21,10n**15n),{seeds,...info}=b;const mode=process.argv[2];let out;if(mode==='construction')out={...info,size:seeds.length};else if(mode==='group'){out=[];for(let i=0;i<seeds.length;i+=256)out.push(mwSieve(seeds,48,[0,1,2],i,Math.min(i+256,seeds.length)));}else if(mode==='xy')out=certifiedClosure(seeds,16,false);else if(mode==='xz')out=certifiedClosure(seeds.map(s=>[s[0],s[2],s[1],s[3],s[5],s[4]]),4,false);else throw Error('choose construction, group, xy or xz');console.log(JSON.stringify(out,null,2));
