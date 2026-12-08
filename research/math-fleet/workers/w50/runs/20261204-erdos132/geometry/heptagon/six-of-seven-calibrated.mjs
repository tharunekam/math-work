// Six pins of a regular heptagon with at most eight squared lengths.
// Elements of the quartic residue field are packed in two quadratic coordinates.

function powMod(x,e,p){let v=1n;for(x=(x%p+p)%p;e;e>>=1n,x=x*x%p)if(e&1n)v=v*x%p;return v;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function field(p){
 const p2=p*p,half=(p+1n)/2n,mod=x=>{x%=p;return x<0n?x+p:x},pow=(x,e)=>powMod(x,e,p);
 function ep(a,b){return mod(a)+p*mod(b);}
 const ea=(x,y)=>ep(x%p+y%p,x/p+y/p),es=(x,y)=>ep(x%p-y%p,x/p-y/p);
 const em=(x,y)=>x<p&&y<p?x*y%p:ep((x%p)*(y%p)-(x/p)*(y/p),(x%p)*(y/p)+(x/p)*(y%p));
 const esc=(x,k)=>x<p?x*k%p:ep((x%p)*k,(x/p)*k);
 const er=x=>pow(x,(p+1n)/4n);
 const char=x=>pow(x,(p-1n)/2n);
 const inv=x=>pow(mod(x),p-2n);
 let nu;for(let b=1n;b<100n;b++)if(char(mod(1n+b*b))===p-1n){nu=ep(1n,b);break;}
 if(!nu)throw Error('quartic generator');
 const einv=x=>{const a=x%p,b=x/p,n=inv(a*a+b*b);return ep(a*n,-b*n)};
 const enu=einv(nu),mulnu=x=>em(nu,x);
 function add(x,y){return x<p2&&y<p2?ea(x,y):ea(x%p2,y%p2)+p2*ea(x/p2,y/p2);}
 function sub(x,y){return x<p2&&y<p2?es(x,y):es(x%p2,y%p2)+p2*es(x/p2,y/p2);}
 function mul(x,y){if(x<p2&&y<p2)return em(x,y);const a=x%p2,b=x/p2,c=y%p2,d=y/p2;return ea(em(a,c),mulnu(em(b,d)))+p2*ea(em(a,d),em(b,c));}
 function sc(x,v){return x<p2?esc(x,v):esc(x%p2,v)+p2*esc(x/p2,v);}
 function sqrtP(x){x=mod(x);const y=er(x);return y*y%p===x?y:null;}
 function sqrtE(x){const a=x%p,b=x/p;if(!b){const c=sqrtP(a);return c!==null?c:p*er(mod(-a));}
  const n=sqrtP(mod(a*a+b*b));if(n===null)return null;
  let c=sqrtP(mod((a+n)*half));if(c===null)c=sqrtP(mod((a-n)*half));if(c===null||c===0n)throw Error('bad base-field square');
  return ep(c,b*inv(2n*c));}
 const roots=new Map();
 function sqrt(x){if(x>=p2)throw Error('radicand above quadratic field');if(roots.has(x))return roots.get(x);let y=sqrtE(x);
  if(y===null){const t=sqrtE(em(x,enu));if(t===null)throw Error('quartic root');y=t*p2;}
  if(mul(y,y)!==x)throw Error('square-root verification');roots.set(x,y);return y;}
 const dist=(a,b)=>mul(sub(a[0],b[0]),sub(a[1],b[1])),key=v=>v.join(',');
 let g;for(let i=2n;i<60n;i++){const v=pow(i,(p-1n)/14n);if(pow(v,7n)===p-1n&&pow(v,2n)!==1n){g=v;break}}
 if(!g)throw Error('14th root');
 const R=Array.from({length:14},(_,i)=>pow(g,BigInt(i))),pins=Array.from({length:6},(_,i)=>[R[2*i+2],R[12-2*i]]);
 const O=[1,2,3].map(i=>mod(2n-R[2*i]-R[14-2*i])),old=new Set(O);
 return {p,p2,half,mod,inv,add,sub,mul,sc,sqrt,dist,key,R,pins,O,old,nu};
}
function heptagonSeeds(F){
 const {p,p2,half,mod,inv,add,sub,mul,sc,sqrt,dist,key,R,pins,O,old}=F;
 const seeds=new Map(),palettes=new Map();
 function insert(q){
  if(mul(q[0],q[1])===1n||q[0]===0n&&q[1]===0n||seeds.has(key(q)))return;
  const S=pins.map(t=>dist(q,t)),K=[...new Set([...O,...S])];if(K.length>8)return;
  const count=S.filter(s=>old.has(s)).length;if(!(count>=2||count>=1&&new Set(S).size<6))return;
  seeds.set(key(q),q);const k=K.map(String).sort().join(',');if(!palettes.has(k))palettes.set(k,{K,seed:[]});palettes.get(k).seed.push(q);
 }
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  const P=pins[i],Q=pins[j],delta=dist(P,Q),id=inv(delta);
  for(const v of O)for(const w of O){const a=mod(delta+v-w),s=sqrt(mod(a*a-4n*delta*v));
   for(const r of [s,sub(0n,s)]){const e=sc(add(a,r),half),f=sub(a,e);
    const q=[add(P[0],sc(e,mod((Q[0]-P[0])*id))),add(P[1],sc(f,mod((Q[1]-P[1])*id)))];
    if(dist(q,P)!==v||dist(q,Q)!==w)throw Error('seed circles');insert(q);}
  }
 }
 for(let j=0;j<7;j++)for(let i=1;i<=6;i++)for(const v of O){
  const a=(2*i-j+14)%14,T=mod(R[a]+R[(14-a)%14]),s=sqrt(mod(T*T-4n*(1n-v)));
  for(const d of [s,sub(0n,s)]){const t=sc(add(T,d),half);insert([sc(t,R[j]),sc(t,R[(14-j)%14])]);}
 }
 return {seeds,palettes};
}

function heptagonExtensions(F,base){
 const {p,p2,half,mod,inv,add,sub,mul,sc,sqrt,dist,key,R,pins,O,old}=F,K=base.K,known=new Set(K),margin=8-K.length;
 const cand=new Map(),spokes=new Map();
 function register(q){
  const pk=key(q);if(cand.has(pk)||mul(q[0],q[1])===1n)return;
  const S=[...new Set(pins.map(h=>dist(q,h)).filter(v=>!known.has(v)))];
  if(S.length>margin)return;cand.set(pk,q);spokes.set(pk,S);
 }
 register([0n,0n]);for(const q of base.seed)register(q);
 const size=margin+3;
 for(let i=0;i<size;i++)for(let j=i+1;j<size;j++)for(let l=j+1;l<size;l++){
  const A=pins[i],B=pins[j],C=pins[l],T=mod(B[1]-A[1]),E=mod(B[0]-A[0]),V=mod(C[1]-A[1]),W=mod(C[0]-A[0]);
  const dt=mod(T*W-E*V);if(!dt)throw Error('singular pin triple');const id=inv(dt),w=mod(W*id),e=mod(E*id),t=mod(T*id),v=mod(V*id);
  for(const r of K)for(const s of K)for(const z of K){
   const m=sub(r,s),n=sub(r,z),q=[sub(sc(m,w),sc(n,e)),sub(sc(n,t),sc(m,v))];
   if(dist(q,A)===r)register(q);
  }
 }
 for(let j=0;j<7;j++)for(let i=1;i<=6;i++)for(const v of K){
  const a=(2*i-j+14)%14,T=mod(R[a]+R[(14-a)%14]),delta=add(mod(T*T-4n),sc(v,4n)),s=sqrt(delta);
  for(const d of [s,sub(0n,s)]){const t=sc(add(T,d),half),q=[sc(t,R[j]),sc(t,R[(14-j)%14])];
   if(dist(q,pins[i-1])!==v)throw Error('axial equation');register(q);}
 }
 const pool=[...cand.values()];
 const pairMemo=new Map();function edge(i,j){if(i>j)[i,j]=[j,i];const k=i*pool.length+j;if(!pairMemo.has(k))pairMemo.set(k,dist(pool[i],pool[j]));return pairMemo.get(k);}
 let maximum=0,visits=0,maxInitial=0;
 for(const z of base.seed){const k=pool.findIndex(q=>key(q)===key(z));if(k<0)throw Error('seed excluded');
  const marked=margin===3,seedWeight=marked&&z[0]===z[1]?0:1;
  const points=[];
  for(let i=0;i<pool.length;i++){if(i===k||marked&&pool[i][0]===pool[i][1])continue;
   const q=pool[i],newV=new Set(spokes.get(key(q)));let zz=edge(i,k);if(!known.has(zz))newV.add(zz);
   if(newV.size<=margin)points.push({id:i,newV:[...newV]});
  }
  maxInitial=Math.max(maxInitial,points.length+seedWeight);
  function walk(chosen,opts,extra){
   visits++;maximum=Math.max(maximum,chosen.length+seedWeight);
   if(chosen.length+seedWeight+opts.length<=maximum)return;
   for(let j=0;j<opts.length;j++){if(chosen.length+seedWeight+opts.length-j<=maximum)break;
    const q=opts[j],n=new Set([...extra,...q.newV]);for(const u of chosen){const len=edge(q.id,u);if(!known.has(len))n.add(len);}
    if(n.size<=margin)walk([...chosen,q.id],opts.slice(j+1),n);
   }
  }
  walk([],points,[]);
 }
 return {labels:K.length,seeds:base.seed.length,pool:pool.length,maxInitial,maximum,lineAllowance:margin===3?8:0,visits};
}

function certifiedPrime(){
 const exponent=1279;
 for(let d=2;d*d<=exponent;d++)if(exponent%d===0)throw Error('Mersenne exponent');
 const Q=(1n<<BigInt(exponent))-1n;
 let l=4n;for(let i=0;i<exponent-2;i++)l=(l*l-2n)%Q;
 if(l!==0n)throw Error('Lucas-Lehmer certificate');
 const k=329n,p=14n*k*Q+1n;
 if(Q*Q<=p||p%4n!==3n||(p-1n)%14n!==0n||p<=1n<<1008n)throw Error('prime size or split');
 if(powMod(2n,p-1n,p)!==1n||gcd(powMod(2n,14n*k,p)-1n,p)!==1n)throw Error('Pocklington certificate');
 return p;
}
function heptagonGrade(){
 const p=certifiedPrime(),F=field(p),S=heptagonSeeds(F),points=[...S.seeds.keys()];
 const rows=[...S.palettes.values()].map((seed,i)=>({palette:i,seedIndices:seed.seed.map(q=>points.indexOf(F.key(q))),
  ...heptagonExtensions(F,seed)}));
 const sectors=[5,6,7].map(labels=>{const a=rows.filter(r=>r.labels===labels);return {labels,
  palettes:a.length,seeds:a.reduce((n,q)=>n+q.seeds,0),maximumKnown:Math.max(...a.map(q=>q.maximum)),
  lineAllowance:a[0].lineAllowance,maximumOffCircle:Math.max(...a.map(q=>q.maximum+q.lineAllowance))};});
 if(S.seeds.size!==261||rows.length!==96||rows.some(r=>r.seedIndices.some(i=>i<0))||sectors.some(r=>6+r.maximumOffCircle>=17))
  throw Error('calibrated 17-site extension unresolved');
 return {pins:[1,2,3,4,5,6],hostOrder:7,prime:String(p),primeCertificate:'p=14*329*(2^1279-1)+1, Lucas-Lehmer and base-2 Pocklington',quarticGenerator:String(F.nu),
  injectivityNormPower:1008,sites:S.seeds.size,palettes:rows.length,sectors,rows};
}
console.log(JSON.stringify(heptagonGrade(),null,2));
