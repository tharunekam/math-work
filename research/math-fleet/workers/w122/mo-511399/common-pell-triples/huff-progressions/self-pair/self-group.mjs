import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t;}return a;},R=(n,d=1n)=>{assert(d!==0n);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];};
const add=(a,b)=>R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>R(a[0]*b[1]-a[1]*b[0],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sq=a=>mul(a,a);
const root=n=>{if(n<0n)throw Error('negative square');if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
function curve(es){const [e,p,q]=es,A=-p-q,B=p*q,point=(x,y)=>{const z=root(x[1]);assert(z*z===x[1]&&z**3n===y[1]&&y[0]**2n===es.reduce((s,e)=>s*(x[0]-e*x[1]),1n));return[x[0],y[0],z];},op=(P,Q,only=false)=>{
 if(!P||!Q){const v=P||Q;return only&&v?[v[0],v[2]**2n]:v;}const[x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,W=v*z2*z;let h,n,X,Y,Z;
 if(U===V){if(S===-W)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(only)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
 else{n=W-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(only)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
 if(Z<0n){Z=-Z;Y=-Y;}const g=gcd(X,Z*Z),r=root(g);assert(r*r===g&&Y%(r*g)===0n);return[X/g,Y/(g*r),Z/r];};
 const invert=P=>P?[P[0],-P[1],P[2]]:null,key=P=>P?P.join('/'):'O';
 function halves(P){if(!P)return[null,...es.map(x=>[x,0n,1n])];const[x,y,z]=P,d=z*z;
  const v=es.map(e=>x-e*d);if(v.some(x=>x<0n))return[];const roots=v.map(root);if(v.some((x,i)=>x!==roots[i]**2n))return[];
  const part=new Map;for(let m=0;m<8;m++){let r=roots.map((t,i)=>m&(1<<i)?-t:t);if(r.reduce((a,b)=>a*b,1n)!==-y)continue;const s=r[0]*r[1]+r[0]*r[2]+r[1]*r[2],H=point(R(x+s,d),R(-y-(r[0]+r[1]+r[2])*s,d*z));assert.equal(key(op(H,H)),key(P));part.set(key(H),H);}return[...part.values()];}
 let tors=halves(null),seen=new Set(tors.map(key));for(let j=0;j<tors.length;j++)for(const H of halves(tors[j]))if(!seen.has(key(H))){seen.add(key(H));tors.push(H);assert(tors.length<=16);}
 return{op,invert,key,halves,tors};}
export function run(s,radius){const [a,b,c]=s.abc.map(BigInt),w=a*b*c,mid=b*c,es=[0n,c*(b-a),b*(c-a)],E=curve(es),{op,invert,key,tors,halves}=E;
 const P0=[mid,w,1n];assert(tors.some(t=>key(t)===key(P0)));const m=s.marks.map(([x,y])=>[mid+w*BigInt(x),w*BigInt(y),1n]);
 const pure=m.find((_,i)=>{const x=BigInt(s.marks[i][0]);return[a,b,c].every(A=>{const n=1n+A*x;return root(n)**2n===n;});});assert(pure);const half=halves(op(pure,P0));assert.equal(half.length,4);
 let gens=[half[0],m.find(t=>t!==pure)],saturations=0,relation=false;
 for(let pass=0;pass<7;pass++){let found=false;for(let mask=1;mask<4&&!found;mask++){if(mask>=1<<gens.length)continue;const S=gens.reduce((v,g,j)=>mask&(1<<j)?op(v,g):v,null);for(const t of tors){const p=op(S,t);if(!p){const id=mask&1?0:1;gens.splice(id,1);relation=true;found=true;break;}const h=halves(p);if(h.length){gens[mask&1?0:1]=h[0];saturations++;found=true;break;}}}if(!found)break;}
 const reduce=zs=>{if(zs.length!==2)return zs;const [u,v]=zs,M=new Set(tors.map(key));let P=null;for(let n=1;n<=12;n++){P=op(P,u);if(M.has(key(op(P,v)))||M.has(key(op(P,invert(v)))))return[u];}P=null;for(let n=1;n<=12;n++){P=op(P,v);if(M.has(key(op(P,u)))||M.has(key(op(P,invert(u)))))return[v];}return zs;};gens=reduce(gens);
 const all=new Map,eligible=new Map,g=gcd(es[1],es[2]),p=es[1]/g,q=es[2]/g;let words=0,visits=0;
 function visit(S){words++;for(const t of tors){const z=op(S,t,true);if(!z)continue;visits++;const[n,d]=z;if(n>mid*d&&(n-mid*d)%(w*d)===0n){const x=(n-mid*d)/(w*d),Y=[a,b,c].reduce((v,A)=>v*(1n+A*x),1n),y=root(Y);assert(y**2n===Y);all.set(String(x),String(y));}
 if(n<=2n*es[2]*d)continue;const N=R(n,g*d);if(q*(q-p)*N[1]*N[1]<p*N[0])eligible.set(N.join('/'),N);}
 }
 let P=null;for(let i=0;i<=radius;i++){if(i)P=op(P,gens[0]);visit(P);if(gens.length>1){let Q=null;for(let j=1;i+j<=radius;j++){Q=op(Q,gens[1]);visit(op(P,Q));if(i)visit(op(P,invert(Q)));}}}
 const charts=new Map,unresolved=[];let ratios=0;for(const[n,d]of eligible.values()){const cap=(n-1n)/(q*d);if(cap>2000000n){unresolved.push([String(n),String(d),String(cap)]);continue;}for(let k=2n;k<=cap;k++){ratios++;const z=n-p*d*k,u=n-q*d*k;if(k*(n-p*d)%z||k*(n-q*d)%u)continue;const B=k*(n-p*d)/z,C=k*(n-q*d)/u,Y=k*B*C,y=root(Y);if(y*y!==Y)continue;const x=gcd(k-1n,gcd(B-1n,C-1n)),abc=[k-1n,B-1n,C-1n].map(r=>r/x);const kk=abc.join();if(!charts.has(kk))charts.set(kk,[]);charts.get(kk).push([String(x),String(y)]);}}
 return{abc:s.abc,radius,torsion:tors.length,points:gens.map(v=>v.map(String)),saturations,relation,words,visits,eligible:eligible.size,quotients:ratios,unresolved,models:[...charts],original:[...all]};}
const rows=JSON.parse(readFileSync(new URL('./self-mixed.json',import.meta.url),'utf8')).rich;
if(process.argv[2]!==undefined){const i=Number(process.argv[2]),r=Number(process.argv[3]||18),out=run(rows[i],r);writeFileSync('group-'+i+'.json',JSON.stringify(out)+'\n');console.log(i,out.original.length,out.models.filter(([k,ms])=>ms.length>=3),out.unresolved.length);}
