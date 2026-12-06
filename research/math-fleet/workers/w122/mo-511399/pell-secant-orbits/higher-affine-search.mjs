import {createHash} from 'node:crypto';
const hash=s=>createHash('sha256').update(s).digest('hex');
function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function modBig(x,m){const r=x%m;return r<0n?r+m:r;}
function invBig(x,m){let k=m,p=1n,q=0n;while(k){const h=x/k;[x,k]=[k,x-h*k];[p,q]=[q,p-h*q];}if(x!==1n)throw Error("no inverse");return modBig(p,m);}
function rootPrime(n,p){if(p===2)return n%2;if(!n)return 0;if(power(n,(p-1)/2,p)!==1)return null;if(p%4===3)return power(n,(p+1)/4,p);let b=2;while(power(b,(p-1)/2,p)===1)b++;let t=p-1,s=0;while(t%2===0){t/=2;s++;}let x=power(n,(t+1)/2,p),v=power(n,t,p),c=power(b,t,p);
 while(v!==1){let z=v,i=0;while(z!==1){z=z*z%p;i++;}if(i>=s)throw Error("prime square");const w=power(c,2**(s-i-1),p);x=x*w%p;c=w*w%p;v=v*c%p;s=i;}return x;}
function exactRoots(D,h){if(h===1)return [0n];let roots=[0n],m=1n;
 for(const [p,e]of factors(h)){const P=BigInt(p),k=2*e;if(D%P===0n)return [];let local;
  if(p===2){local=[1n];let d=2n;for(let j=1;j<k;j++){const r=d*2n,ext=[];for(const x of local)for(const v of [x,x+d])if((v*v-D)%r===0n)ext.push(v);local=ext;d=r;}}
  else{const v=rootPrime(Number(D%P),p);if(v===null)return [];let x=BigInt(v),d=P,inv=invBig(2n*x%P,P);
   for(let j=1;j<k;j++){x+=d*modBig(((D-x*x)/d)*inv,P);d*=P;}local=[x,d-x];}
  const n=P**BigInt(k),iv=invBig(m%n,n),out=[];for(const u of roots)for(const v of local)out.push(u+m*modBig((v-u)*iv,n));roots=out;m*=n;if(!roots.length)break;}
 return roots;}
function positiveInputs(abc,seed,height){
  const co=abc.map(BigInt),[A,B,C]=co,marks=new Set(seed.map(String));
  if((C-A-B)%(A*B)===0n&&(C-A-B)/(A*B)>0n)marks.add(String((C-A-B)/(A*B)));
  const filters=[];
  for(const p of primes(173).filter(p=>p>=5)){
    const abc=co.map(v=>Number(v%BigInt(p))),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
    const ok=Array.from({length:p},(_,j)=>sq[abc.reduce((s,a)=>s*(1+a*j)%p,1)]),sum=ok.reduce((s,v)=>s+v,0);if(sum===p)continue;
    const words=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=ok[j%p]<<j;
    for(let j=0;j<p;j++){words[j]=w;w=(w>>>1)|(ok[(j+32)%p]<<31);}filters.push({p,sum,words});
  }
  filters.sort((a,b)=>a.sum*b.p-b.sum*a.p);
  const size=Math.floor(height/32)+1,live=Uint32Array.from({length:size},(_,i)=>i),words=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filters){let k=0;for(let j=0;j<n;j++){const i=live[j],w=words[i]&f.words[32*i%f.p];if(w){words[i]=w;live[k++]=i;}}n=k;if(!n)break;}
  const prod=x=>co.reduce((s,a)=>s*(1n+a*x),1n);
  for(let j=0;j<n;j++){const i=live[j];let w=words[i];while(w){const bit=w&-w,t=32*i+31-Math.clz32(bit);w^=bit;if(t<1||t>height)continue;const F=prod(BigInt(t));if(sqrt(F)**2n===F)marks.add(String(t));}}
  for(const t of marks){const F=prod(BigInt(t));if(sqrt(F)**2n!==F)throw Error("false input");}
  return [...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
function saturation(co){
const [a,b,c]=co,N=a*b*c,roots=[-a*b,-a*c,-b*c],A=a*b+a*c+b*c,B=N*(a+b+c),F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x);
const normalized=(u,v,w)=>{if(!w)return null;let g=gcd(u<0n?-u:u,w*w),d=sqrt(g);if(d*d!==g||v%(d*g))throw Error('normal');u/=g;v/=d*g;w/=d;if(w<0n){w=-w;v=-v;}return [u,v,w]};
const inv=P=>P?[P[0],-P[1],P[2]]:null;
const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;const [u,v,w]=P,[x,y,z]=Q,w2=w*w,z2=z*z,D=u*z2-x*w2,L=v*z2*z-y*w2*w;
 if(!D){if(L||!v)return null;const num=3n*u*u+2n*A*u*w2+B*w2*w2,den=2n*v,w3=w*den,h=num*num-(A*w2+2n*u)*den*den;return normalized(h,num*(u*den*den-h)-v*den**3n,w3);}
 const dz=w*z*D,h=L*L-(A*w2*z2+u*z2+x*w2)*D*D;return normalized(h,L*(x*w2*D*D-h)-y*(w*D)**3n,dz);};
return {add,inv,N,F,roots};}
function primeList(n){const a=new Uint8Array(n+1),ps=[];for(let p=2;p<=n;p++)if(!a[p]){ps.push(p);for(let k=p*p;k<=n;k+=p)a[k]=1;}return ps;}
function squareTable(l){const s=new Int8Array(l).fill(-1);s[0]=0;for(let i=1;i<l;i++)s[i*i%l]=1;return s;}
function normInputs(u,v,m,digits){
  const K=BigInt(m*u*v*(u+v)),U=BigInt(u),V=BigInt(v),M=BigInt(m),rhs=BigInt(2/(m*v)),d0=2*v*(u+v),k=2*u+v,fac=factors(d0),D=fac.reduce((z,[p,e])=>e%2?z*BigInt(p):z,1n),sq=sqrt(BigInt(d0)/D),BB=10n**BigInt(digits),max=K*BB-V,kB=BigInt(k),k2=kB*kB,div=[1],out=[];
  for(const [p,e]of factors(k)){const n=div.length;let q=1;for(let j=1;j<=e;j++){q*=p;for(let i=0;i<n;i++)div.push(q*div[i]);}}
  function offer(Z,W){if(Z<=0n||Z>max||W<0n||W%sq||Z*Z-D*W*W!==k2||(Z+V)%K)return;const b=(Z+V)/K,t=(U-V)*b-rhs;if(t<=0n||t%(U+V))return;const a=t/(U+V),R=M*U*U,H=M*V*(U+V)/2n,mi=M*V*V,c=a+b+a*b*R;
   for(const x of [mi,R,H]){const f=(1n+a*x)*(1n+b*x)*(1n+c*x);if(sqrt(f)**2n!==f)throw Error('invalid third');}
   out.push({u,v,m,abc:[a,b,c].map(String),marks:[mi,H,R].map(String)});
  }
  if(D===1n){let ds=[1n];for(const[p,e]of factors(k)){const n=ds.length;let q=1n;for(let j=1;j<=2*e;j++){q*=BigInt(p);for(let i=0;i<n;i++)ds.push(q*ds[i]);}}for(const lo of ds){const hi=k2/lo;if(hi<lo||(hi+lo)%2n)continue;offer((hi+lo)/2n,(hi-lo)/2n);}}
  else{const ir=sqrt(D),floor=(x,y)=>{let t=x/y;return x%y&&(x<0n)!==(y<0n)?t-1n:t;};
   for(const g0 of div){const g=BigInt(g0),h=k/g0,h2=BigInt(h)**2n;for(const root of exactRoots(D,h)){let P=-root,Q=h2,p0=0n,p1=1n,q0=1n,q1=0n;
    for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,W=g*q;if(D*W*W>=max*max)break;const Z=g*(h2*p+root*q);
     if(Z>0n&&Z<=max&&Z*Z-D*W*W===k2)offer(Z,W);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
   }}offer(kB,0n);}
  return [...new Map(out.map(r=>[r.abc[0],r])).values()].sort((a,b)=>BigInt(a.abc[0])<BigInt(b.abc[0])?-1:1);}
function higherSweep(limit,digits){let cases=0,rows=[],counts=[];for(let u=2;u<=limit;u++)for(const [v,m]of [[1,1],[1,2],[2,1]]){if(u<=v||gcd(u,v)!==1||m*v*(u+v)%2||(2/(m*v))%gcd(u-v,u+v))continue;cases++;const r=normInputs(u,v,m,digits);if(r.length){counts.push({u,v,m,found:r.length});rows.push(...r);}}
 return {uMax:limit,bDigits:digits,cases,models:rows.length,counts,rows};}function affinePencils(limit,indexLimit){
 const filters=primeList(149).filter(x=>x>3).map(p=>({p,s:squareTable(p)})),found=[],errors=[],tally={uMax:limit,indexLimit,pencils:0,cases:0,exact:0,models:0,nonempty:0}; 
 for(let u=2;u<=limit;u++)for(const [v,m]of [[1,1],[1,2],[2,1]]){
  if(u<=v||gcd(u,v)!==1||m*v*(u+v)%2)continue;const delta=u-v,plus=u+v,M=m*v*v,R=m*u*u,h=m*v*plus/2;
  const g=gcd(delta,plus),rhs=2/(m*v);if(rhs%g)continue;const A=delta/g,B=plus/g;let a0=0;while(a0<A&&(plus*a0+rhs)%delta)a0++;if(a0===A)throw Error('residue');if(!a0)a0=A;const b0=(plus*a0+rhs)/delta;
  tally.pencils++;const masks=filters.map(({p,s})=>{const ah=(b0%p)*(h%p)%p,ab=(B%p)*(h%p)%p,y=(2*u%p+(plus%p)*(a0%p)%p*(R%p))%p,dy=(plus%p)*(A%p)%p*(R%p)%p,sq=Uint8Array.from({length:p},(_,i)=>s[(delta%p)*((1+ah+ab*i)%p)%p*((y+dy*i)%p)%p]>=0),count=sq.reduce((a,b)=>a+b,0),arr=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=sq[j%p]<<j;for(let j=0;j<p;j++){arr[j]=w;w=w>>>1|sq[(j+32)%p]<<31;}return {p,count,arr};}).filter(z=>z.count<z.p).sort((a,b)=>a.count*b.p-b.count*a.p);
  const size=Math.ceil(indexLimit/32),live=Uint32Array.from({length:size},(_,i)=>i),bits=new Uint32Array(size).fill(0xffffffff);let max=size;
  for(const z of masks){let w=0;for(let j=0;j<max;j++){let i=live[j];const t=bits[i]&z.arr[32*i%z.p];if(t){live[w++]=i;bits[i]=t;}}max=w;}
  tally.cases+=indexLimit;let count=0;for(let j=0;j<max;j++){let i=live[j],t=bits[i];while(t){let ix=32*i+31-Math.clz32(t&-t);t&=t-1;if(ix>=indexLimit)continue;const a=BigInt(a0+A*ix),b=BigInt(b0+B*ix),c=a+b+a*b*BigInt(R),dh=BigInt(h),D=BigInt(delta)*(1n+b*dh)*(2n*BigInt(u)+BigInt(plus)*a*BigInt(R));tally.exact++;const d=sqrt(D);if(d*d!==D)continue;const seed=[M,h,R].map(BigInt);for(const x of seed){const y=(1n+a*x)*(1n+b*x)*(1n+c*x);if(sqrt(y)**2n!==y)throw Error('false seed');}
     if(new Set(seed.map(String)).size!==3)throw Error('duplicate height');found.push({u,v,m,index:ix,abc:[a,b,c].map(String),marks:seed.map(String),square:String(d)});count++;}
  }if(count)tally.nonempty++;tally.models+=count;
 }return {tally,found};}function realArithmetic(co,digits){
const [a,b,c]=co,N=a*b*c,S=a*b+a*c+b*c,T=a+b+c,K=10n**BigInt(digits),unit=t=>[t*K,t*K];
const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;},ceil=(x,y)=>-floor(-x,y),min=xs=>xs.reduce((a,b)=>a<b?a:b),max=xs=>xs.reduce((a,b)=>a>b?a:b);
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],minus=(x,y)=>[x[0]-y[1],x[1]-y[0]],neg=x=>[-x[1],-x[0]],scale=(x,n)=>n>=0n?[x[0]*n,x[1]*n]:[x[1]*n,x[0]*n];
const divide=(x,y)=>{if(y[0]<=0n&&y[1]>=0n)throw Error('zero interval');const vals=[x[0]*K,x[1]*K];return [min(vals.flatMap(i=>y.map(j=>floor(i,j)))),max(vals.flatMap(i=>y.map(j=>ceil(i,j))))];};
const times=(x,y)=>{const v=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [floor(min(v),K),ceil(max(v),K)];};
function group(P,Q,same=false){if(!P)return Q;if(!Q)return P;const [x,y]=P,[z,t]=Q;
 const h=same?divide(plus(plus(scale(times(x,x),3n*N),scale(x,2n*S)),unit(T)),scale(y,2n)):divide(minus(t,y),minus(z,x));
 const top=minus(times(h,h),unit(S)),u=minus(minus([floor(top[0],N),ceil(top[1],N)],x),z),v=minus(times(h,minus(x,u)),y);return [u,v];}
const inv=P=>P?[P[0],neg(P[1])]:null;
function mul(P,n){if(n<0n)return mul(inv(P),-n);let q=null;for(const t of n.toString(2)){if(q)q=group(q,q,true);if(t==='1')q=group(q,P);}return q;}
const pt=(x,y)=>[unit(x),unit(y)];
return {pt,mul,group,inv,integerWindow:x=>[ceil(x[0],K),floor(x[1],K)],floor,ceil,K};}
function cancellationRow(row){
 const u=BigInt(row.u),v=BigInt(row.v),m=BigInt(row.m),co=row.abc.map(BigInt),[a,b,c]=co,mi=m*v*v,R=m*u*u,F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x);
 for(const e of [1,2,4]){const precision=e*(4*row.abc[0].length+85),lib=realArithmetic(co,precision),{pt,mul,group,inv,integerWindow}=lib;
  try{const P=pt(mi,(1n+b*mi)*(1n+u*m*v*a)),Q=pt(R,(1n+a*R)*(1n+b*R)),z=group(mul(P,v),inv(mul(Q,u))),[lo,hi]=integerWindow(z[0]);if(hi-lo>12n)continue;
   let genuine=[];for(let x=lo<1n?1n:lo;x<=hi;x++){const f=F(x);if(sqrt(f)**2n===f)genuine.push(String(x));}
   return {u:row.u,v:row.v,m:row.m,a:String(a),precision,integerCount:lo>hi?0:Number(hi-lo+1n),genuine};
  }catch(error){if(error.message!=='zero interval')throw error;}
 }throw Error('insufficient precision');}function deepen(row,cap,L){
const co=row.abc.map(BigInt),[a,b,c]=co,{add,inv,N,F,roots}=saturation(co),s=row.marks.map(BigInt),g=co.reduce(gcd),abc=co.map(v=>v/g),base=s.map(x=>String(x*g)),height=positiveInputs(abc,base,cap),marks=new Set(height),nco=abc[0]*abc[1]*abc[2],zs=[0n,s[0],s[1]],gen=zs.map(x=>{let y=sqrt(F(x));if(y*y!==F(x))throw Error('input');return [N*x,N*y,1n];});
function rec(i,P,l,first){if(i===3){for(const T of [null,...roots.map(r=>[r,0n,1n])]){let Q=add(P,T);if(!Q)continue;const [x,y,w]=Q,d=N*w*w,top=x*g;if(top>=d&&top%d===0n){const h=top/d,k=abc.reduce((z,b)=>z*(1n+b*h),1n);if(sqrt(k)**2n!==k)throw Error('invalid group point');marks.add(String(h));}}return;}
 rec(i+1,P,l,first);for(const sg of first?[1n]:[-1n,1n]){let Q=P;const pp=sg<0n?inv(gen[i]):gen[i];for(let j=1;j<=l;j++){Q=add(Q,pp);rec(i+1,Q,l-j,false);}}}
if(L)rec(0,null,L,true);
return {u:row.u,v:row.v,m:row.m,a:String(a),abc:abc.map(String),gcd:String(g),cap,L,marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};}function towerControls(){
 const controls=[];
 for(let t=1;t<=22;t++){
  const T=BigInt(t),even=t%2===0,u=even?2n*T*T+1n:T*T+2n,w=even?T*T+1n:T*T+4n,ss=even?4n*u*u-2n:u*u-2n,offset=even?2n:4n;
  let back=2n,tr=ss;for(let j=1n;;j++){
   if(j%2n&&(offset*j-T)%w===0n){const m=1n,v=even?1n:2n,den=u*(u+v),value=even?(2n*u+1n)*tr/2n:(u+1n)*tr/2n;
    if((value+1n)%den)throw Error('tower coefficient');const b=(value+1n)/den,num=(u-v)*b-2n/(m*v);
    if(num%(u+v))throw Error('tower integrality');const a=num/(u+v);
    if(a>0n){const M=m*v*v,h=m*v*(u+v)/2n,R=m*u*u,c=a+b+a*b*R;for(const x of [M,h,R]){const p=(1n+a*x)*(1n+b*x)*(1n+c*x);if(sqrt(p)**2n!==p)throw Error('tower input');}
     controls.push({t,u:String(u),v:String(v),j:String(j),digits:String(a).length});break;}}
   [back,tr]=[tr,ss*tr-back];
  }
 }return controls;}function makeReceipt(projected,direct,deep,cancel,controls){
 const digest=r=>hash(JSON.stringify(r)),pencils=projected.counts;
 const examples=pencils.map(({u,v,m,found})=>{const r=projected.rows.find(x=>x.u===u&&x.v===v&&x.m===m);return {u,v,m,found,first:r.abc,marks:r.marks};});
 const directKeys=new Set(direct.found.map(r=>[r.u,r.v,r.m,r.abc[0]].join('/'))),projectedKeys=new Set(projected.rows.filter(r=>{const {u,v,m}=r,d=u-v,j=gcd(d,u+v),A=d/j;let a=0;while(a<A&&((u+v)*a+2/(m*v))%d)a++;if(!a)a=A;const k=(BigInt(r.abc[0])-BigInt(a))/BigInt(A);return k>=0n&&k<BigInt(direct.tally.indexLimit);}).map(r=>[r.u,r.v,r.m,r.abc[0]].join('/')));
 if(directKeys.size!==projectedKeys.size||[...directKeys].some(k=>!projectedKeys.has(k)))throw Error('independent direct box');
 return {uMax:projected.uMax,coefficientDigits:projected.bDigits,pencils:projected.cases,models:projected.models,nonempty:pencils.length,projectedDigest:digest(projected.rows),examples,direct:direct.tally,deep:{curves:deep.length,smallPairs:deep.reduce((a,r)=>a+r.cap,0),radiusCounts:deep.reduce((m,r)=>(m[r.L]=(m[r.L]||0)+1,m),{}),extra:deep.filter(r=>r.marks.length>3),digest:digest(deep)},cancellation:{curves:cancel.length,integral:cancel.filter(r=>r.integerCount>0).length,exactControls:cancel.filter(r=>r.u===2&&r.genuine.length===1).length,outside:cancel.filter(r=>r.u!==2&&r.genuine.length),maxPrecision:Math.max(...cancel.map(r=>r.precision)),digest:digest(cancel)},towerControls:controls};
}
function execute(){
 const projected=higherSweep(1200,200),direct=affinePencils(1200,262144),deep=projected.rows.filter(r=>r.u>2).sort((a,b)=>BigInt(a.abc[0])<BigInt(b.abc[0])?-1:1).map(r=>{const d=r.abc[0].length;return deepen(r,1048576,d<=6?11:d<=15?8:d<=35?6:d<=85?4:3);});
 return makeReceipt(projected,direct,deep,projected.rows.map(cancellationRow),towerControls());
}
console.log(JSON.stringify(execute(),null,2));
