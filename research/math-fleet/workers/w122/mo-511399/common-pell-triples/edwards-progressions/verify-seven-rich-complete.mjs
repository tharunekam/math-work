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
 const globally=(n)=>{let v=0n;if(n<0n){v|=1n;n=-n;}for(let i=1;i<support.length;i++){const p=support[i];while(n%p===0n){n/=p;v^=1n<<BigInt(i);}}if(n!==1n){let a=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const b=(a+n/a)>>1n;if(b>=a)break;a=b;}if(a*a!==n)throw Error('global support');}return v;};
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
}
function smallDoubles(P,Q,mu=0.5){
 const p=BigInt(P),q=BigInt(Q),gg=gcd(p,q),L=p*q*(q-p)/gg,K=4n*L*L;
 const radicand=K*q*q,den=(q-p)**2n;let c=1n;while(c**3n*den<radicand)c*=2n;let lo=c/2n,hi=c;while(hi-lo>1n){const mid=(lo+hi)/2n;if(mid**3n*den<radicand)lo=mid;else hi=mid;}if(mu!==0.5)throw Error('fixed exp(4)<55');
 const Nmax=55n*hi,Dmax=root(Nmax/q),candidates=[];let divisors=0;
 function factor(n,fx){for(let z=2n;z*z<=n;z+=z===2n?1n:2n)while(n%z===0n){n/=z;fx.set(z,(fx.get(z)||0)+1);}if(n>1n)fx.set(n,(fx.get(n)||0)+1);}
 const qf=new Map;factor(q,qf);
 for(let D=1n;D<=Dmax;D++){const f=new Map(qf),s=new Map;factor(D,s);for(const[z,v]of s)f.set(z,(f.get(z)||0)+2*v);
 const a=[1n],prod=q*D*D;for(const [z,e]of f){const old=a.length;let y=1n;for(let j=1;j<=e;j++){y*=z;for(let i=0;i<old;i++)if((a[i]*y)**2n<=prod)a.push(a[i]*y);}}
 for(const z of a){divisors++;const w=prod/z;if((z+w)%2n||z===w)continue;const u=(z+w)/2n,N=u*u;if(N>Nmax||gcd(N,D)!==1n)continue;const V=N-p*D*D,v=root(V);if(v*v!==V)continue;const t=(w-z)/2n;candidates.push([N,D,u*v*t].map(String));}
 }return{L:String(L),K:String(K),Nmax:String(Nmax),Dmax:String(Dmax),divisors,candidates};}
function finiteMW(P,Q,source,maximumIndex,nmax=20000){
 const ps=[];for(let p=3;p<=nmax;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)ps.push(p);}
 const targets=ps.filter(p=>p<=maximumIndex),ranks=new Map(targets.map(n=>[n,[]])),witnesses=[],tor=[];let orderGcd=0,isog=null;
 const gcd=(a,b)=>b?gcd(b,a%b):a,md=(a,p)=>(a%p+p)%p,inv=(a,p)=>{let b=p,x=1,v=0;while(b){const t=Math.floor(a/b);[a,b]=[b,a-t*b];[x,v]=[v,x-t*v];}return md(x,p);};
 function rank(rows,p){const A=rows.map(r=>r.slice());let i=0;for(let j=0;j<source.length&&i<A.length;j++){let q=i;while(q<A.length&&!A[q][j])q++;if(q===A.length)continue;[A[i],A[q]]=[A[q],A[i]];const k=inv(A[i][j],p);A[i]=A[i].map(x=>x*k%p);for(let t=0;t<A.length;t++)if(t!==i){const d=A[t][j];A[t]=A[t].map((u,s)=>md(u-d*A[i][s],p));}i++;}return i;}
 for(const l of ps){if(P%l===0||Q%l===0||(Q-P)%l===0)continue;const pa=P%l,qa=Q%l,chi=new Int8Array(l);chi.fill(-1);chi[0]=0;for(let j=1;j<l;j++)chi[j*j%l]=1;let order=1+l;for(let x=0;x<l;x++)order+=chi[md((x*(x-pa)%l)*(x-qa),l)];
 const ng=gcd(order,orderGcd);if(ng!==orderGcd){tor.push([l,order]);orderGcd=ng;}if(l!==3&&!isog&&md((l+1-order)**2-4*l,3)===2)isog=[l,order];
 function plus(U,V){if(!U)return V;if(!V)return U;const[x,y]=U,[z,w]=V;let t;if(x===z){if((y+w)%l===0)return null;t=md((3*x*x-2*(pa+qa)*x+pa*qa)*inv(2*y%l,l),l);}else t=md((w-y)*inv(md(z-x,l),l),l);const X=md(t*t+pa+qa-x-z,l);return[X,md(t*(x-X)-y,l)];}
 function mul(U,n){let s=null;while(n){if(n%2)s=plus(s,U);U=plus(U,U);n=Math.floor(n/2);}return s;}
 const points=source.map(([x,y,z])=>{const den=Number(z%BigInt(l));if(!den)return null;const d=inv(den,l);return[md(Number(x%BigInt(l)),l)*d%l*d%l,md(Number(y%BigInt(l)),l)*d%l*d%l*d%l];});
 for(const p of targets){const rs=ranks.get(p);if(rs.length===source.length||order%p||order%(p*p)===0)continue;const images=points.map(U=>mul(U,order/p)),first=images.find(x=>x);if(!first)continue;
 const table=new Map;let u=null;for(let j=0;j<p;j++){table.set(String(u),j);u=plus(u,first);}if(u!==null||table.size!==p)throw Error('torsion image');
 const row=images.map(x=>table.get(String(x)));if(row.includes(undefined))throw Error('missing image');
 if(rank([...rs,row],p)>rs.length){rs.push(row);witnesses.push({indexPrime:p,aux:l,groupOrder:order,image:row});}
 }
 if(orderGcd===4&&isog&&[...ranks.values()].every(r=>r.length===source.length))break;
 }
 return{torsion:tor,isogeny:isog,witnesses,ranks:[...ranks].map(([p,x])=>[p,x.length])};
}
const enc=(_,x)=>typeof x==='bigint'?String(x):x;
const rows=[{"d":["67","3267"],"roots":["0","201","9801"],"basis":[["9801/49","470448/343"],["121/1","9680/1"]]},{"d":["37","8112"],"roots":["0","111","24336"],"basis":[["1521/16","387855/64"],["676/9","218348/27"]]},{"d":["59","9075"],"roots":["0","177","27225"],"basis":[["27225/169","18295200/2197"],["121/1","13552/1"],["3025/64","6609625/512"]]},{"d":["101","21675"],"roots":["0","303","65025"],"basis":[["289/1","16184/1"],["65025/484","408291975/10648"],["7225/64","19110125/512"]]},{"d":["97","22707"],"roots":["0","291","68121"],"basis":[["68121/256","86854275/4096"],["841/4","271643/8"],["68121/400","298983069/8000"]]},{"d":["113","23409"],"roots":["0","113","23409"],"basis":[["2601/25","582624/125"],["81/1","7776/1"]]},{"d":["5779","23104"],"roots":["0","5779","23104"],"basis":[["5776/1","17328/1"],["1444/1","368220/1"]]}];
const catalog=readFileSync(new URL('../origin-catalog/origin-catalog.mjs',import.meta.url),'utf8').split('export {')[0];
const calc=Function(catalog+"function makeModel(z){const roots=z.roots.map(BigInt),gens=z.basis.map(([x,y])=>{const [a,b]=x.split('/').map(BigInt),[c,d]=y.split('/').map(BigInt),v=isqrt(b);if(v*v!==b||v**3n!==d||c*c!==roots.reduce((t,e)=>t*(a-e*b),1n))throw Error('source points');return[a,c,v];});return{roots,gens,op:jacobian(roots),rank:gens.length};}function totalHeight(x,z,P,Q,iter=4){const p=BigInt(P),q=BigInt(Q),B=p*q,A=-p-q;let zz=z*z;for(let i=0;i<iter;i++){const f=(x*x-B*zz*zz)**2n,g=4n*x*zz*(x*x+A*x*zz+B*zz*zz);[x,zz]=rat(f,g);}const n=BigInt((abs(x)>zz?abs(x):zz).toString(2).length),den=6n*4n**BigInt(iter)*10000n,lo=1000n*(3n*(n-1n)*6931n-470n*10000n),hi=1000n*(3n*n*6932n+65n*10000n);return[(lo-(lo<0n?den-1n:0n))/den,ceil(hi,den)];}\nfunction rankThreeHeight(M){const r=M.gens.length,G=Array.from({length:r},()=>Array(r)),p=M.roots[1],q=M.roots[2],k=5;if((1n+p*q)**2n>=10n**28n||4n*(1n+p+q+p*q)>=10n**28n)throw Error('height constants');\n const diag=M.gens.map(P=>totalHeight(P[0],P[2],p,q,k));for(let i=0;i<r;i++)for(let j=0;j<=i;j++){if(i===j){G[i][i]=diag[i];continue;}const s=M.op.add(M.gens[i],M.gens[j]),h=totalHeight(s[0],s[2],p,q,k),l=h[0]-diag[i][1]-diag[j][1],u=h[1]-diag[i][0]-diag[j][0];G[i][j]=G[j][i]=[(l-(l<0n?1n:0n))/2n,(u+(u>0n?1n:0n))/2n];}\n const matrix=G.map((r,i)=>r.map(([x,y])=>x+y)),radius=G.map(r=>r.reduce((s,[x,y])=>s+y-x,0n)).reduce((a,b)=>a>b?a:b);\n const positive=x=>Array.from({length:r},(_,i)=>i+1).every(k=>det(matrix.slice(0,k).map((r,i)=>r.slice(0,k).map((a,j)=>a-(i===j?x:0n))))>0n);\n let lo=0n,hi=100000n;while(hi-lo>1n){const m=(hi+lo)/2n;if(positive(2n*m+radius))lo=m;else hi=m;}\n const upper=det(matrix.map((r,i)=>r.map((u,j)=>u+(i===j?radius:0n))));return{steps:k,gram:G,lowerMilli:lo,upperDetNumerator:upper,upperDetDenominator:2000n**BigInt(r)};}\nfunction classSearch(M,bound){\n const [zero,P,Q]=M.roots,g=gcd(P,Q),p=P/g,q=Q/g,op=M.op;\n const ms=M.gens.map(pt=>{const arr=[null];for(let j=1;j<=bound;j++)arr.push(op.add(arr.at(-1),pt));return arr;});\n let words=0,finite=0;const hits=new Map;\n function visit(i,point,signed,word){if(i===ms.length){\n   words++;for(let j=-1;j<3;j++){const xp=j<0?point:op.shift(point,j);if(!xp)continue;\n    finite++;const [n,d]=xp;if(n<=2n*Q*d)continue;const [x,y]=rat(n,d*g);if(q*(q-p)*y*y>=p*x)continue;hits.set(x+'/'+y,[...word,j,String(x),String(y)]);}\n   return;\n  }for(let k=signed?-bound:0;k<=bound;k++){let v=ms[i][Math.abs(k)];if(k<0)v=[v[0],-v[1],v[2]];visit(i+1,op.add(point,v,i+1===ms.length),signed||k!==0,[...word,k]);}\n }\n visit(0,null,false,[]);const eligible=[...hits.values()],e=factorEngine(),charts=allModels({roots:[p,q],eligible},e);return{bound,words,finite,eligible,...charts};\n}\nfunction archRich(z,lowerMilli){const M=makeModel(z),rank=M.gens.length,q=M.roots[2],precision=rank===3?1800:1390,angle=logs(M,precision);if(angle.period[0]*1000n<=10n**BigInt(precision))throw Error('period bound');\n const stages=[[rank===3?1640:1240,400],[20,4]],lattices=stages.map(([c,h])=>lattice(angle,c,h)),caps=stages.map(([c,h])=>Number(isqrt((694n*BigInt((q+(2000n*10n**BigInt(c-h))**2n+1n).toString(2).length)+11000n)/BigInt(lowerMilli)))+1);\n if(caps[0]>=10000)throw Error('first lattice bound');return{angle,lattices,caps,charts:classSearch(M,caps[1])};}"+";const z=arguments[0],fl=arguments[1],M=makeModel(z),gram=rankThreeHeight(M),r=M.rank;\nconst smallHeight=fl.candidates.map(([x,d])=>totalHeight(BigInt(x),BigInt(d),M.roots[1],M.roots[2]));if(smallHeight.some(v=>v[0]<=2000n))throw Error('height floor');\nconst targetNumer=(r===2?64n:32n)*gram.upperDetNumerator, targetDen=(r===2?9n:1n)*gram.upperDetDenominator;\nlet indexCeiling=1;while(BigInt(indexCeiling)**2n*targetDen<targetNumer)indexCeiling++;\nreturn {smallHeight,gram,indexCeiling,gens:M.gens,numerical:archRich(z,gram.lowerMilli)};");
const printed=JSON.parse(readFileSync(new URL('./seven-rich-complete.json',import.meta.url),'utf8'));
const selected=process.argv[2]===undefined?null:Number(process.argv[2]);if(selected!==null&&(!Number.isInteger(selected)||selected<0||selected>=rows.length))throw Error('row 0..6');
for(const [i,z]of rows.entries()){
 if(selected!==null&&i!==selected)continue;
 const [p,q]=z.roots.slice(1).map(Number),rank=z.basis.length,descent=exactLocalDescent(p,q,z.basis.map(([x])=>x.split('/'))),heightFloor=smallDoubles(p,q);
 if(descent.knownDimension!==rank+2||descent.upperDimension!==rank+2)throw Error('rank and 2-saturation');
 const {smallHeight,gram,indexCeiling,gens,numerical}=calc(z,heightFloor),reduction=finiteMW(p,q,gens,indexCeiling,16000);
 if(reduction.ranks.some(([a,k])=>k!==rank)||reduction.torsion.reduce((g,[l,n])=>gcd(g,BigInt(n)),0n)!==4n||!reduction.isogeny)throw Error('rational group / odd isogenies');
 for(const v of [BigInt(p)*BigInt(q),BigInt(q)*BigInt(q-p)])if(root(v)**2n===v)throw Error('additional split vertex');
 if(JSON.stringify({...z,descent,heightFloor,smallHeight,gram,indexCeiling,reduction,numerical},enc)!==JSON.stringify(printed[i]))throw Error('immutable row '+i);
 console.log(JSON.stringify({d:z.d,rank,cap:numerical.caps[1],models:numerical.charts.models}));
}
