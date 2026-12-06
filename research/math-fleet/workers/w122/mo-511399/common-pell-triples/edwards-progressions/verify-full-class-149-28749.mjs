import {readFileSync} from 'node:fs';
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function exactLocalDescent(P,Q,provided=[]){
 const es=[0n,BigInt(P),BigInt(Q)];const primes=n=>{let d=BigInt(n),l=[];for(let p=2n;p*p<=d;p+=p===2n?1n:2n)if(d%p===0n){l.push(p);while(d%p===0n)d/=p;}if(d>1n)l.push(d);return l;};
 const support=[-1n,...[...new Set([2n,...primes(P),...primes(Q),...primes(BigInt(Q)-BigInt(P))])].sort((a,b)=>a<b?-1:1)];
 const basis=(vectors)=>{const red=[];for(let v of vectors){for(const b of red)if((v^b)<v)v^=b;if(v){red.push(v);red.sort((a,b)=>a>b?-1:1);}}return red;};
 const included=(v,red)=>{for(const b of red)if((v^b)<v)v^=b;return v===0n;};
 const dot=(x,y)=>{let m=x&y,p=0;while(m){m&=m-1n;p^=1;}return p;};
 function modPow(b,n,p){b=(b%p+p)%p;let a=1n;while(n){if(n&1n)a=a*b%p;b=b*b%p;n>>=1n;}return a;}
 const gamma=(n,p)=>{if(!n)throw Error('zero local element');if(p===-1n)return n<0n?1:0;let v=0;while(n%p===0n){n/=p;v^=1;}if(p===2n){const u=Number((n%8n+8n)%8n),m={1:0,3:1,5:2,7:3};return v+2*m[u];}return v+(modPow(n,(p-1n)/2n,p)===1n?0:2);};
 const delta=(x,d)=>es.map((e,i)=>{const z=x-e*d;if(z)return z*d;return es.reduce((n,g,j)=>i===j?n:n*(e-g),1n);});
 const globally=(n)=>{let v=0n;if(n<0n){v|=1n;n=-n;}for(let i=1;i<support.length;i++){const p=support[i];while(n%p===0n){n/=p;v^=1n<<BigInt(i);}}if(n!==1n)throw Error('global support');return v;};
 const S=support.length,constraints=[],regions=[],masks=[...es.map(e=>delta(e,1n)),...provided.map(([n,d])=>delta(BigInt(n),BigInt(d)))].map(([n,d])=>globally(n)|(globally(d)<<BigInt(S)));
 for(const p of support){const m=p===-1n?1:p===2n?3:2,target=p===-1n?1:p===2n?3:2,range=1<<(2*m);let elements=[],witnesses=[];
 const at=(n,d)=>{const z=delta(n,d),bits=z.map(x=>gamma(x,p));if(bits[0]^bits[1]^bits[2])return;const v=BigInt(bits[0]+(bits[1]<<m));if(included(v,elements))return;elements=basis([...elements,v]);witnesses.push([String(n),String(d),Number(v)]);};
 for(const e of es)at(e,1n);
 for(let i=1;i<=600&&elements.length<target;i++){
  const v=BigInt(i);for(const step of p===-1n?[1n]:[1n,p,p*p,p**3n,p**4n])for(const e of es)for(const s of [1n,-1n]){at(e+s*v*step,1n);if(p>1n)at(e*step+s*v,step);}
 }
 if(elements.length!==target)throw Error('local dimension at '+p+' '+elements.length);
 const bits=support.map(n=>gamma(n,p));const all=[];for(let c=1;c<range;c++)if(elements.every(b=>!dot(BigInt(c),b))){let row=0n;for(let i=0;i<S;i++){if(dot(BigInt(c),BigInt(bits[i])))row|=1n<<BigInt(i);if(dot(BigInt(c),BigInt(bits[i]<<m)))row|=1n<<BigInt(S+i);}if(row)all.push(row);}
 const local=basis(all);regions.push({p:String(p),witnesses,rows:local.map(String)});constraints.push(...local);
 }
 const equations=basis(constraints),ground=basis(masks);if(masks.some(m=>equations.some(e=>dot(m,e))))throw Error('known point rejected');return{roots:[0,P,Q],support:support.map(String),knownDimension:ground.length,upperDimension:2*S-equations.length,rankUpper:2*S-equations.length-2,knownMasks:masks.map(String),regions};
}function smallDoubles(P,Q,mu=0.5){
 const p=BigInt(P),q=BigInt(Q),gg=gcd(p,q),L=p*q*(q-p)/gg,K=4n*L*L;
 const radicand=K*q*q,den=(q-p)**2n;let c=1n;while(c**3n*den<radicand)c*=2n;let lo=c/2n,hi=c;while(hi-lo>1n){const mid=(lo+hi)/2n;if(mid**3n*den<radicand)lo=mid;else hi=mid;}if(mu!==0.5)throw Error('fixed exp(4)<55');
 const Nmax=55n*hi,Dmax=root(Nmax/q),candidates=[];let divisors=0;
 function factor(n,fx){for(let z=2n;z*z<=n;z+=z===2n?1n:2n)while(n%z===0n){n/=z;fx.set(z,(fx.get(z)||0)+1);}if(n>1n)fx.set(n,(fx.get(n)||0)+1);}
 const qf=new Map;factor(q,qf);
 for(let D=1n;D<=Dmax;D++){const f=new Map(qf),s=new Map;factor(D,s);for(const[z,v]of s)f.set(z,(f.get(z)||0)+2*v);
 const a=[1n],prod=q*D*D;for(const [z,e]of f){const old=a.length;let y=1n;for(let j=1;j<=e;j++){y*=z;for(let i=0;i<old;i++)if((a[i]*y)**2n<=prod)a.push(a[i]*y);}}
 for(const z of a){divisors++;const w=prod/z;if((z+w)%2n||z===w)continue;const u=(z+w)/2n,N=u*u;if(N>Nmax||gcd(N,D)!==1n)continue;const V=N-p*D*D,v=root(V);if(v*v!==V)continue;const t=(w-z)/2n;candidates.push([N,D,u*v*t].map(String));}
 }return{L:String(L),K:String(K),Nmax:String(Nmax),Dmax:String(Dmax),divisors,candidates};}function finiteMW(P,Q,source,nmax=10000){
 const ps=[];for(let p=3;p<=nmax;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)ps.push(p);}
 const targets=[3,5,7,11,13,17,19],ranks=new Map(targets.map(n=>[n,[]])),witnesses=[],tor=[];let orderGcd=0,isog=null;
 const gcd=(a,b)=>b?gcd(b,a%b):a,md=(a,p)=>(a%p+p)%p,inv=(a,p)=>{let b=p,x=1,v=0;while(b){const t=Math.floor(a/b);[a,b]=[b,a-t*b];[x,v]=[v,x-t*v];}return md(x,p);};
 function rank(rows,p){const A=rows.map(r=>r.slice());let i=0;for(let j=0;j<3&&i<A.length;j++){let q=i;while(q<A.length&&!A[q][j])q++;if(q===A.length)continue;[A[i],A[q]]=[A[q],A[i]];const k=inv(A[i][j],p);A[i]=A[i].map(x=>x*k%p);for(let t=0;t<A.length;t++)if(t!==i){const d=A[t][j];A[t]=A[t].map((u,s)=>md(u-d*A[i][s],p));}i++;}return i;}
 for(const l of ps){if(P%l===0||Q%l===0||(Q-P)%l===0)continue;const pa=P%l,qa=Q%l,chi=new Int8Array(l);chi.fill(-1);chi[0]=0;for(let j=1;j<l;j++)chi[j*j%l]=1;let order=1+l;for(let x=0;x<l;x++)order+=chi[md((x*(x-pa)%l)*(x-qa),l)];
 const ng=gcd(order,orderGcd);if(ng!==orderGcd){tor.push([l,order]);orderGcd=ng;}if(l!==3&&!isog&&md((l+1-order)**2-4*l,3)===2)isog=[l,order];
 function plus(U,V){if(!U)return V;if(!V)return U;const[x,y]=U,[z,w]=V;let t;if(x===z){if((y+w)%l===0)return null;t=md((3*x*x-2*(pa+qa)*x+pa*qa)*inv(2*y%l,l),l);}else t=md((w-y)*inv(md(z-x,l),l),l);const X=md(t*t+pa+qa-x-z,l);return[X,md(t*(x-X)-y,l)];}
 function mul(U,n){let s=null;while(n){if(n%2)s=plus(s,U);U=plus(U,U);n=Math.floor(n/2);}return s;}
 const points=source.map(([x,y,z])=>{const den=Number(z%BigInt(l));if(!den)return null;const d=inv(den,l);return[Number(x%BigInt(l))*d%l*d%l,Number(y%BigInt(l))*d%l*d%l*d%l];});
 for(const p of targets){const rs=ranks.get(p);if(rs.length===3||order%p||order%(p*p)===0)continue;const images=points.map(U=>mul(U,order/p)),first=images.find(x=>x);if(!first)continue;
 const table=new Map;let u=null;for(let j=0;j<p;j++){table.set(String(u),j);u=plus(u,first);}if(u!==null||table.size!==p)throw Error('torsion image');
 const row=images.map(x=>table.get(String(x)));if(row.includes(undefined))throw Error('missing image');
 if(rank([...rs,row],p)>rs.length){rs.push(row);witnesses.push({indexPrime:p,aux:l,groupOrder:order,image:row});}
 }
 if(orderGcd===4&&isog&&[...ranks.values()].every(r=>r.length===3))break;
 }
 return{torsion:tor,isogeny:isog,witnesses,ranks:[...ranks].map(([p,x])=>[p,x.length])};
}function independentDivisors(n,p,q){
 function factor(x){const result=[];for(let v=2n;v*v<=x;v+=v===2n?1n:2n)if(x%v===0n){let e=0;while(x%v===0n){x/=v;e++;}result.push([v,e]);}if(x>1n)result.push([x,1]);return result;}
 const both=[factor(n),factor(n-p)],f=new Map;for(const a of both)for(const[v,e]of a)f.set(v,(f.get(v)||0)+e);
 const ds=[1n];for(const[v,e]of f){let z=1n,nn=ds.length;for(let j=1;j<=e;j++){z*=v;for(let i=0;i<nn;i++)ds.push(z*ds[i]);}}
 let tests=0,found=[];for(const w of ds){if(w>=n||(n-w)%p)continue;const k=(n-w)/p;if(k<=1n||k*q>=n)continue;tests++;if(k*(n-p)%w||k*(n-q)%(n-k*q))continue;found.push([k,k*(n-p)/w,k*(n-q)/(n-k*q)].map(String));}
 return{factors:both.map(a=>a.map(([x,y])=>[String(x),y])),divisors:ds.length,tests,found};
}
const p=3129,q=603729,gens=[[12321n,2402595n,2n],[1369n,1204720n,1n],[67081n,781359488n,9n]];
const descent=exactLocalDescent(p,q,gens.map(([x,y,z])=>[x,z*z]));if(descent.knownDimension!==5||descent.upperDimension!==5)throw Error('rank');
const floor=smallDoubles(p,q),finite=finiteMW(p,q,gens);
if(finite.ranks.some(r=>r[1]!==3)||finite.torsion.reduce((g,[l,v])=>gcd(g,BigInt(v)),0n)!==4n)throw Error('saturation');
const catalog=readFileSync(new URL('../origin-catalog/origin-catalog.mjs',import.meta.url),'utf8').split('export {')[0];
const calculated=Function(catalog+"function totalHeight(x,z,P,Q,iter=4){const p=BigInt(P),q=BigInt(Q),B=p*q,A=-p-q;let zz=z*z;for(let i=0;i<iter;i++){const f=(x*x-B*zz*zz)**2n,g=4n*x*zz*(x*x+A*x*zz+B*zz*zz);[x,zz]=rat(f,g);}const n=BigInt((abs(x)>zz?abs(x):zz).toString(2).length),den=6n*4n**BigInt(iter)*10000n,lo=1000n*(3n*(n-1n)*6931n-470n*10000n),hi=1000n*(3n*n*6932n+65n*10000n);return[(lo-(lo<0n?den-1n:0n))/den,ceil(hi,den)];}\nfunction rankThreeHeight(M){const G=Array.from({length:3},()=>Array(3)),p=M.roots[1],q=M.roots[2],k=5;if((1n+p*q)**2n>=10n**28n||4n*(1n+p+q+p*q)>=10n**28n)throw Error('height constants');\n const diag=M.gens.map(P=>totalHeight(P[0],P[2],p,q,k));for(let i=0;i<3;i++)for(let j=0;j<=i;j++){if(i===j){G[i][i]=diag[i];continue;}const s=M.op.add(M.gens[i],M.gens[j]),h=totalHeight(s[0],s[2],p,q,k),l=h[0]-diag[i][1]-diag[j][1],u=h[1]-diag[i][0]-diag[j][0];G[i][j]=G[j][i]=[(l-(l<0n?1n:0n))/2n,(u+(u>0n?1n:0n))/2n];}\n const matrix=G.map((r,i)=>r.map(([x,y])=>x+y)),radius=G.map(r=>r.reduce((s,[x,y])=>s+y-x,0n)).reduce((a,b)=>a>b?a:b);\n const positive=x=>[1,2,3].every(k=>det(matrix.slice(0,k).map((r,i)=>r.slice(0,k).map((a,j)=>a-(i===j?x:0n))))>0n);\n let lo=0n,hi=100000n;while(hi-lo>1n){const m=(hi+lo)/2n;if(positive(2n*m+radius))lo=m;else hi=m;}\n const upper=det(matrix.map((r,i)=>r.map((u,j)=>u+(i===j?radius:0n))));return{steps:k,gram:G,lowerMilli:lo,upperDetNumerator:upper,upperDetDenominator:2000n**3n};}function classCoordinates(M,bound){\n const [zero,rawP,rawQ]=M.roots,unit=gcd(rawP,rawQ),p=rawP/unit,q=rawQ/unit,op=M.op;\n const multiples=M.gens.map(P=>{const ms=[null];for(let i=1;i<=bound;i++)ms.push(op.add(ms.at(-1),P));return ms;});\n const get=(i,k)=>{const P=multiples[i][Math.abs(k)];return k<0?[P[0],-P[1],P[2]]:P;};\n let words=0,dest=0;const hits=new Map;\n for(let a=0;a<=bound;a++)for(let b=a?-bound:0;b<=bound;b++){const S=op.add(get(0,a),get(1,b));\n for(let c=(a||b)?-bound:0;c<=bound;c++){words++;const T=op.add(S,get(2,c),true);\n for(let t=-1;t<3;t++){const xp=t<0?T:op.shift(T,t);if(!xp)continue;dest++;const [n,d]=xp;if(n<=2n*rawQ*d)continue;const[x,y]=rat(n,d*unit);\n if(q*(q-p)*y*y>=p*x)continue;hits.set(x+'/'+y,{word:[a,b,c,t],z:[x,y].map(String)});}\n }}\n let ratios=0,integral=0,squares=0;const models=new Map;\n for(const m of hits.values()){const [n,d]=m.z.map(BigInt);for(let k=2n;k*q*d<n;k++){ratios++;const w=n-k*p*d,z=n-k*q*d;\n if(k*(n-p*d)%w||k*(n-q*d)%z)continue;integral++;const B=k*(n-p*d)/w,C=k*(n-q*d)/z,Y=isqrt(k*B*C);if(Y*Y!==k*B*C)continue;squares++;const x=gcd(gcd(k-1n,B-1n),C-1n),abc=[k-1n,B-1n,C-1n].map(u=>u/x),key=abc.join(',');\n if(abc.reduce((z,v)=>z*(1n+x*v),1n)!==Y*Y)throw Error('cubic');if(!models.has(key))models.set(key,[]);models.get(key).push([String(x),String(Y)]);}}\n return {bound,words,dest,eligible:[...hits.values()],ratios,integral,squares,models:[...models]};\n}const roots=[0n,3129n,603729n],M={roots,op:jacobian(roots),gens:[[12321n,2402595n,2n],[1369n,1204720n,1n],[67081n,781359488n,9n]],rank:3};\nfor(const [x,y,z]of M.gens){if(y*y!==roots.reduce((s,e)=>s*(x-e*z*z),1n))throw Error('basis point');}\nconst G=rankThreeHeight(M),angles=logs(M,1800);if(angles.period[0]*1000n<=10n**1800n)throw Error('period');\nconst stages=[[1640,400],[20,4]],lattices=stages.map(([c,h])=>lattice(angles,c,h)),caps=stages.map(([c,h])=>Number(isqrt((694n*BigInt((roots[2]+(2000n*10n**BigInt(c-h))**2n+1n).toString(2).length)+11000n)/G.lowerMilli))+1);\nif(caps[0]>=10000)throw Error('stage');const measurements=arguments[0].map(([x,z])=>totalHeight(BigInt(x),BigInt(z),3129,603729,4));\nif(measurements.some(a=>a[0]<=2000n)||G.upperDetNumerator>=13n*G.upperDetDenominator)throw Error('height index');\nreturn {logs:{angles,lattices,caps,heights:G},measurements,origins:classCoordinates(M,caps[1])};")(floor.candidates);
const end=independentDivisors(17813301044n,149n,28749n);
const result={descent,floor,finite,...calculated,independent:end},encode=(_,v)=>typeof v==='bigint'?String(v):v;
if(JSON.stringify(result,encode)!==JSON.stringify(JSON.parse(readFileSync(new URL('./full-class-149-28749.json',import.meta.url),'utf8'))))throw Error('stored results differ');
console.log(JSON.stringify({rank:3,box:calculated.logs.caps,eligible:calculated.origins.eligible.length,models:calculated.origins.models}));
