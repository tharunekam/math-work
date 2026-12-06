import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
function recordTable(html) {
 const plain=html=>html.replace(/<sup>(.*?)<\/sup>/gi,'^$1').replace(/<sub>(.*?)<\/sub>/gi,'_$1').replace(/<[^>]*>/g,'').replace(/&amp;/g,'&').trim();
 const ans=[];
 for(const m of html.matchAll(/<pre\b[^>]*>([\s\S]*?)<\/pre>/gi)){
  const s=plain(m[1]);if(!/Independent points/i.test(s)||!/Torsion points/i.test(s))continue;
  const author=plain([...html.slice(0,m.index).matchAll(/<p\b[^>]*>([\s\S]*?)<\/p>/gi)].at(-1)[1]);const lhs=s.slice(0,s.indexOf('=')).replace(/\s+/g,'');
  const gen=[...s.matchAll(/P_(\d+)\s*=\s*\[([^,\]]+),([^\]]+)\]/g)].map((m,i)=>{if(Number(m[1])!==i+1)throw Error('source order');return [m[2].trim(),m[3].trim()]});
  const tor=[...s.split(/Torsion points\s*:/i)[1].split(/Independent points/i)[0].matchAll(/\[([^,\]]+),([^\]]+)\]/g)].map(m=>[m[1].trim(),m[2].trim()]);
  ans.push({author,lhs,gen,tor});
 }
 return ans;
}
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 const rat=(n,d=1n)=>{if(!d)throw Error('infinite fraction');if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];};
 const parse=s=>{let [n,d='1']=s.replace(/\s/g,'').split('/');return rat(BigInt(n),BigInt(d));};
 const plusR=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);const times=(a,k)=>rat(a[0]*k,a[1]);
 function root(x){if(x<2n)return x;let s=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let t=(s+x/s)/2n;if(t>=s)return s;s=t;}}

const key=P=>P?P.join('/'):'O';
function model(roots){
 const rs=roots.map(BigInt),A=-rs.reduce((s,v)=>s+v,0n),B=rs[0]*rs[1]+rs[1]*rs[2]+rs[0]*rs[2],C=-rs[0]*rs[1]*rs[2];
 function check(P){if(P&&P[1]**2n!==rs.reduce((s,r)=>s*(P[0]-r*P[2]**2n),1n))throw Error('cubic identity');}
 function norm(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),h=root(g);if(h*h!==g||y%(g*h)||z%h)throw Error('weighted gcd');return [x/g,y/(g*h),z/h];}
 function add(P,Q){if(!P||!Q)return P||Q;const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let n,h,X,Y,Z;
   if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);Y=n*(x*h*h-X)-y*h*h*h;}
   else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);Y=n*(U*h*h-X)-S*h*h*h;}
   return norm(X,Y,Z);
 }

 return {rs,A,B,C,check,norm,add};
}
function inputCurve(field){
 const a1=field.lhs.includes('xy')?1n:0n,a3=field.lhs.endsWith('+y')?1n:0n;
 const clean=x=>x.replace(/\\\s*/g,'').replace(/,\s*6\s*$/,'').trim();
 function point(values){let [x,y]=values.map(clean).map(parse);y=plusR(times(y,8n),plusR(times(x,4n*a1),[4n*a3,1n]));x=times(x,4n);const z=root(x[1]);if(z*z!==x[1]||z**3n!==y[1])throw Error('weighted point');return [x[0],y[0],z];}
 const ts=field.tor.map(point),gs=field.gen.map(point),rs=ts.filter(P=>!P[1]).map(P=>{if(P[2]!==1n)throw Error('integer roots');return P[0];}).sort((a,b)=>a<b?-1:1),M=model(rs);
 if(rs.length!==3||![11,15].includes(ts.length))throw Error('listed torsion');
 for(const P of [...ts,...gs])M.check(P);
 const n=(ts.length+1)/2;
 function order(P){let Q=null;for(let i=1;i<=n;i++){Q=M.add(Q,P);if(!Q)return i;}return 0;}
 const T=ts.find(P=>order(P)===n);if(!T)throw Error('torsion exponent');
 const reps=[null];for(let i=1;i<n/2;i++)reps.push(M.add(reps.at(-1),T));
 const full=reps.flatMap(P=>[P,...rs.map(r=>M.add(P,[r,0n,1n]))]);
 if(full.length!==ts.length+1||new Set(full.map(key)).size!==full.length||ts.some(P=>!full.some(Q=>key(P)===key(Q))))throw Error('torsion basis');
 return {author:field.author,roots:rs.map(String),gs:gs.map(P=>P.map(String)),tor:ts.map(P=>P.map(String)),reps:reps.map(P=>P&&P.map(String))};
}
function halves(M,P){if(!P)return [];const {rs,add,check,norm}=M,[x,y,z]=P,z2=z*z,ss=[],out=[];
 for(const r of rs){let a=x-r*z2;if(a<0n)return [];let u=root(a);if(u*u!==a)return [];ss.push(u);}
 for(let mask=0;mask<8;mask++){const [a,b,c]=ss.map((x,i)=>mask>>i&1?-x:x);if(a*b*c!==-y)continue;
  const t=a*b+a*c+b*c,Q=norm(x+t,-y-(a+b+c)*t,z);check(Q);if(key(add(Q,Q))!==key(P))throw Error('halving');out.push(Q);}
 return out;
}
function twoTorsionData(M){const {rs,add}=M,all=new Map([[key(null),null],...rs.map(r=>{const P=[r,0n,1n];return [key(P),P];})]);
 for(let d=2;d<8;d*=2){for(const P of [...all.values()])for(const Q of halves(M,P))all.set(key(Q),Q);}
 const tors=[...all.values()],reps=[];
 for(const P of tors)if(!reps.some(R=>{const X=add(P,R?[R[0],-R[1],R[2]]:null);return !X||!X[1];}))reps.push(P);
 if(tors.length!==4*reps.length)throw Error('torsion cosets');return {tors,reps};
}
function search(field,radius,mode){
 const M=model(field.roots),{rs,add}=M,gs=field.gs.map(P=>P.map(BigInt)),reps=mode==='source'?field.reps.map(P=>P&&P.map(BigInt)):mode==='three'?[null]:twoTorsionData(M).reps;
 const multiples=gs.map(G=>{let v=[null];for(let i=0;i<radius;i++)v.push(add(v.at(-1),G));return v;});
 let maximum=null,minimum=null,emitted=0,words=0,pass=0;const candidates=new Map(),dest=new Map();
 const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
 function emit(u,v){if(v<0n){u=-u;v=-v;}if(u<=rs[2]*v)return;const x=rat(u,v);[u,v]=x;
   if(!pass){emitted++;if(!maximum||lt(maximum,x))maximum=x;}
   if(pass&&!lt(x,minimum))dest.set(u+'/'+v,x);
   const [d0,d1,d2]=rs.map(r=>u-r*v),g01=gcd(d0,rs[1]-rs[0]),g02=gcd(d0,rs[2]-rs[0]),g12=gcd(d1,rs[2]-rs[1]);
   const L=d0*d1*d2*gcd(g01,g02)/(g01*g02*g12),next=[u+L,v];
   if(!pass){if(!minimum||lt(next,minimum))minimum=next;}
   else if(!lt(maximum,next))candidates.set(u+'/'+v,{u,v,L,abc:[L/d0,L/d1,L/d2]});
 }
 function base(P){if(!P)return;const [u,,z]=P,v=z*z;emit(u,v);for(let i=0;i<3;i++){const e=rs[i],t=u-e*v;if(t)emit(e*t+(e-rs[(i+1)%3])*(e-rs[(i+2)%3])*v,t);}}
 function rec(P,remaining,start){if(!pass)words++;for(const R of reps)base(add(P,R));for(let i=start;i<gs.length;i++){
     for(let j=1;j<=remaining;j++){const Q=multiples[i][j];rec(add(P,Q),remaining-j,i+1);if(P)rec(add(P,[Q[0],-Q[1],Q[2]]),remaining-j,i+1);}
 }}
 rec(null,radius,0);
 if(!emitted||!maximum||!minimum)throw Error('empty identity component');
 let maximumInputs=0,hits=[];
 if(!lt(maximum,minimum)){
    pass=1;rec(null,radius,0);
    for(const c of candidates.values()){let xs=[];for(const [u,v] of dest.values()){
       const n=u*c.v-c.u*v,d=v*c.L;if(n<=0n||n%d)continue;const x=n/d,val=c.abc.reduce((r,a)=>r*(1n+a*x),1n),y=root(val);if(y*y!==val)throw Error('chart');xs.push(String(x));
    }maximumInputs=Math.max(maximumInputs,xs.length);if(xs.length>=2)hits.push({abc:c.abc.map(String),x:xs});}
 }
 return {author:field.author,rank:gs.length,radius,words,positiveAbscissasCounted:emitted,minimumNext:minimum.map(String),largest:maximum.map(String),eligible:candidates.size,maximumInputs,hits};
}

function thirdImage(field){const M=model(field.roots),{rs,add}=M,gs=field.gs.map(P=>P.map(BigInt)),tor=field.tor.map(P=>P.map(BigInt));
 const K=tor.find(P=>!add(add(P,P),P)),neg=P=>P?[P[0],-P[1],P[2]]:null;
 if(!K||K[2]!==1n||!K[1])throw Error('rational three kernel');
 const xr=P=>rat(P[0],P[2]**2n),yr=P=>rat(P[1],P[2]**3n);
 function velu(P){if(!P||key(P)===key(K)||key(P)===key(neg(K)))return null;let x=xr(P),y=yr(P);
  for(const Q of [K,neg(K)]){const R=add(P,Q);x=plusR(plusR(x,xr(R)),times(xr(Q),-1n));y=plusR(plusR(y,yr(R)),times(yr(Q),-1n));}
  const z=root(x[1]);if(z*z!==x[1]||z**3n!==y[1])throw Error('three quotient denominator');return [x[0],y[0],z];}
 const roots=rs.map(r=>velu([r,0n,1n])).map(P=>{if(P[1]||P[2]!==1n)throw Error('three quotient root');return P[0]}).sort((a,b)=>a<b?-1:1),E=model(roots),pts=gs.map(velu);for(const P of pts)E.check(P);
 return {author:field.author,roots:roots.map(String),gs:pts.map(P=>P.map(String)),kernel:K.map(String)};
}
function neighbours(field){const rs=field.roots.map(BigInt),gs=field.gs.map(P=>P.map(BigInt)),out=[];
 for(let j=0;j<3;j++){const r=rs[j],u=rs[(j+1)%3],w=rs[(j+2)%3],e=(r-u)*(r-w),v=2n*r-u-w;if(e<=0n)continue;
  const d=root(e);if(d*d!==e)continue;const roots=[0n,v-2n*d,v+2n*d].sort((a,b)=>a<b?-1:1),E=model(roots);
  function map(P){const [x,y,z]=P,z2=z*z,t=x-r*z2;if(!t)return null;
   const X=rat(y*y,z2*t*t),Y=rat(y*(t*t-e*z2*z2),z*z2*t*t),D=root(X[1]);if(D*D!==X[1]||D**3n!==Y[1])throw Error('two quotient denominator');
   const Q=[X[0],Y[0],D];E.check(Q);return Q;}
  out.push({author:field.author,roots:roots.map(String),gs:gs.map(map).map(P=>P.map(String)),kernel:String(r)});
 }return out;
}
function splitGraph(field){
 function equal(a,b){const A=a.roots.map(BigInt),B=b.roots.map(BigInt),p=A[1]-A[0],q=A[2]-A[0],r=B[1]-B[0],s=B[2]-B[0];
  if(p*s!==q*r)return false;const u=root(p*r);return u*u===p*r;}
 const out=[{...field,route:[]}];
 for(let i=0;i<out.length;i++)for(const z of neighbours(out[i])){if(out.some(v=>equal(v,z)))continue;
  out.push({...z,route:[...out[i].route,z.kernel]});if(out.length>8)throw Error('class order');}
 return out;
}
function secondSaturation(field){const M=model(field.roots),gs=field.gs.map(P=>P.map(BigInt)),{tors}=twoTorsionData(M),points=new Map();
 for(let mask=1;mask<2**gs.length;mask++){let P=null;for(let j=0;j<gs.length;j++)if(mask>>j&1)P=M.add(P,gs[j]);
  for(const T of tors){const h=halves(M,M.add(P,T));if(h.length){points.set(mask,h[0]);break;}}}
 const basis=[];
 for(let mask of points.keys()){for(const z of basis)if(mask>>z.p&1)mask^=z.m;if(!mask)continue;let p=0;while(!(mask>>p&1))p++;
  for(const z of basis)if(z.m>>p&1)z.m^=mask;basis.push({p,m:mask});basis.sort((a,b)=>a.p-b.p);}
 if(points.size+1!==2**basis.length)throw Error('half space');const next=gs.slice();
 for(const z of basis){const p=points.get(z.m);if(!p)throw Error('missing pivot');next[z.p]=p;}
 return {author:field.author,index:2**basis.length,basis:basis.map(z=>z.m),roots:field.roots,gs:next.map(P=>P.map(String)),torsion:tors.length,kernel:field.kernel};
}

function thirdSaturation(source,image){
 const O=model(source.roots),E=model(image.roots),G=source.gs.map(P=>P.map(BigInt)),IG=image.gs.map(P=>P.map(BigInt)),K=image.kernel.map(BigInt);
 const r=K[0],rank=G.length,R=-9n*r-4n*E.A,neg=P=>P?[P[0],-P[1],P[2]]:null;
 if(K[2]!==1n||E.A!==O.A)throw Error('model normalization');
 function primeTest(p){
  const v=n=>Number((n%BigInt(p)+BigInt(p))%BigInt(p)),mod=n=>(n%p+p)%p,inv=Array(p).fill(0);inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=p-mod(Math.floor(p/i)*inv[p%i]);const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;
  const a=v(O.A),b=v(O.B),rr=E.rs.map(v),U=mod(v(R)*inv[3]);if(new Set(rr).size!==3||new Set(O.rs.map(v)).size!==3)return null;
  const fp=mod(3*U*U+2*a*U+v(E.B)),f=rr.reduce((s,x)=>mod(s*(U-x)),1),img=new Set([-1]);
  for(let x=0;x<p;x++)if(x!==U&&sq[rr.reduce((s,y)=>mod(s*(x-y)),1)]){const d=inv[mod(x-U)],z=mod(x+2*fp*d+4*f*mod(d*d));img.add(mod((z-mod(8*a*inv[3]))*inv[9%p]));}
  function pt(P){if(!P||!v(P[2]))return null;const z=inv[v(P[2])],z2=z*z%p;return [v(P[0])*z2%p,v(P[1])*z2%p*z%p];}
  function add(P,Q){if(!P||!Q)return P||Q;const [x,y]=P,[u,t]=Q;if(x===u&&mod(y+t)===0)return null;
   const m=x===u?mod((3*x*x+2*a*x+b)*inv[2*y%p]):mod((t-y)*inv[mod(u-x)]),X=mod(m*m-a-x-u);return [X,mod(m*(x-X)-y)];}
  const bs=[...G,K].map(pt),ns=bs.map(P=>P?[P[0],mod(-P[1])]:null);
  return w=>{let P=null;for(let j=0;j<w.length;j++)if(w[j])P=add(P,w[j]===1?bs[j]:ns[j]);return img.has(P?P[0]:-1);};
 }
 const words=[];function visit(w,oriented){if(w.length===rank){if(oriented)for(const t of [0,1,-1])words.push([...w,t]);return;}
  visit([...w,0],oriented);visit([...w,1],true);if(oriented)visit([...w,-1],true);}
 visit([],false);let cand=words,primes=[];
 for(let p=7;p<=673;p+=6){let prime=true;for(let z=2;z*z<=p;z++)if(p%z===0){prime=false;break;}if(!prime)continue;const test=primeTest(p);if(!test)continue;
  const next=cand.filter(test);if(next.length<cand.length){primes.push([p,cand.length-next.length]);cand=next;}if(!cand.length)break;}
 function point(w,bs,M){let P=null;for(let j=0;j<w.length;j++)if(w[j])P=M.add(P,w[j]===1?bs[j]:neg(bs[j]));return P;}
 const checked=[],directions=new Map();
 for(const w of cand){const P=point(w,[...G,K],O),q=point(w.slice(0,-1),IG,E);if(!P||!P[1]||!q)throw Error('free dependence');
  const [x,,z]=P,z2=z*z,D=3n*z2,ca=-9n*z2*r-12n*z2*E.A-27n*x,cb=2n*z2*z2*(3n*R*R+6n*E.A*R+9n*E.B),cc=4n*z2**3n*(R**3n+3n*E.A*R*R+9n*E.B*R+27n*E.C);
  const F=t=>((t+ca)*t+cb)*t+cc;if(cc>=0n)throw Error('nonreal dual kernel');let a=0n,b=1n;while(F(b)<0n)b*=2n;
  while(b-a>1n){const t=(a+b)/2n;if(F(t)<0n)a=t;else b=t;}if(F(b))throw Error('unlifted modular candidate');
  const tx=rat(b+z2*R,D),den=root(tx[1]);if(den*den!==tx[1])throw Error('lift denominator');const yy=E.rs.reduce((s,r)=>s*(tx[0]-r*tx[1]),1n);if(yy<0n)throw Error('negative lift');
  const y=root(yy);if(y*y!==yy)throw Error('lift ordinate');let V=[tx[0],y,den],M=E.add(E.add(V,V),V);
  if(key(neg(M))===key(q))V=neg(V);else if(key(M)!==key(q))throw Error('rational third division');
  const d=w.slice(0,-1),k=d.join(',');if(directions.has(k))throw Error('duplicate rational third division');directions.set(k,V);checked.push(d);
 }
 const basis=[],red=a=>a%3===0?0:a%3===1||a%3===-2?1:-1;
 for(const v of checked){let a=v.slice();for(const row of basis){const t=a[row.pivot];if(t)for(let j=0;j<a.length;j++)a[j]=red(a[j]-t*row.a[j]);}
  const i=a.findIndex(Boolean);if(i<0)continue;if(a[i]<0)a=a.map(x=>-x);for(const row of basis){const t=row.a[i];if(t)for(let j=0;j<a.length;j++)row.a[j]=red(row.a[j]-t*a[j]);}
  basis.push({a,pivot:i});basis.sort((x,y)=>x.pivot-y.pivot);}
 if(2*checked.length+1!==3**basis.length)throw Error('third-division space count');const gs=IG.slice();
 for(const {a,pivot} of basis){const Q=directions.get(a.join(','));if(!Q)throw Error('third pivot');gs[pivot]=Q;}
 return {rank,index:3**basis.length,local:primes,remaining:cand.length,lifts:checked.length,basis:basis.map(v=>v.a),gs:gs.map(P=>P.map(String)),roots:image.roots,author:image.author};
}

export {inputCurve,search,thirdImage,splitGraph,neighbours,secondSaturation,thirdSaturation,recordTable,gcd,root,model,halves,twoTorsionData,key,rat,parse,plusR,times};
export async function records(directory){
 const meta=[{"name":"z2z6.html","bytes":6471,"gitBlob":"0d41f5ade3148cd456815ceb03e4fbe38ab13180"},{"name":"z2z6old5.html","bytes":160679,"gitBlob":"3411b84cca4e29ffc365487596a2a61c8e340fd8"},{"name":"z2z8.html","bytes":64631,"gitBlob":"8fbfdaa12a1e43abe7b9c40ab258f265ddbe2c79"}],out=[];
 for(const table of meta){let bytes;
  if(directory)bytes=readFileSync(join(directory,table.name));else{const r=await fetch('https://raw.githubusercontent.com/dujella/dujella.github.io/7dac28574513324aadb5cff4f6093a6e0d31ed2f/tors/'+table.name);if(!r.ok)throw Error('record source');bytes=Buffer.from(await r.arrayBuffer());}
  assert.equal(bytes.length,table.bytes);assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),table.gitBlob);
  out.push(...recordTable(bytes.toString('utf8')).map(inputCurve));
 }return out;
}
export function descent(rows){
 const third=rows.slice(0,113).map(s=>thirdSaturation(s,thirdImage(s)));
 const second=rows.slice(113).map(source=>{const graph=splitGraph(source);assert.equal(graph.length,3);
  const first=secondSaturation(graph[1]),other=neighbours(first).find(q=>q.kernel===graph[2].kernel);assert(other);return [first,secondSaturation(other)];});
 return {sourceCommit:'7dac28574513324aadb5cff4f6093a6e0d31ed2f',tables:[{"name":"z2z6.html","bytes":6471,"gitBlob":"0d41f5ade3148cd456815ceb03e4fbe38ab13180"},{"name":"z2z6old5.html","bytes":160679,"gitBlob":"3411b84cca4e29ffc365487596a2a61c8e340fd8"},{"name":"z2z8.html","bytes":64631,"gitBlob":"8fbfdaa12a1e43abe7b9c40ab258f265ddbe2c79"}],third,second};
}
if(import.meta.url===pathToFileURL(process.argv[1]).href){const result=descent(await records(process.argv[2]));
 assert.deepEqual(result,JSON.parse(readFileSync(new URL('./record-isogeny-descent.json',import.meta.url),'utf8')));
 console.log('Verified all 113 third-isogeny and 68 successive second-isogeny subgroup preimages.');
}
