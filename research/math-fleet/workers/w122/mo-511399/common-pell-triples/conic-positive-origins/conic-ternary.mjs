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
const src=readFileSync('rational-new.tsv','utf8').trim().split('\n').filter(Boolean);
const by=new Map;
for(const line of src){const [a,b,c,r,t,y]=line.split(' ').map(BigInt);const k=[a,b,c].join();if(!by.has(k))by.set(k,[]);by.get(k).push([r,t,y]);}
const models=JSON.parse(readFileSync('conic-source.json'));
let table=[];
function positive(a,b,c,x){const val=(1n+a*x)*(1n+b*x)*(1n+c*x),y=root(val);return y*y===val?y:null;}
function common(a,b){const d=a[1]*b[1]/gcd(a[1],b[1]);return R(gcd(a[0]*(d/a[1]),b[0]*(d/b[1])),d);}
function lcm(a,b){return a/gcd(a,b)*b;}
function apply(s){
  const[a,b,c]=s.abc.map(BigInt),w=a*b*c,mid=b*c,es=[0n,c*(b-a),b*(c-a)],{op,invert,tors,key,halves}=curve(es);
  const g=gcd(es[1],es[2]),p=es[1]/g,q=es[2]/g;
  const known=[[0n,1n,1n],...(by.get([a,b,c].join())||[]),...s.marks.map(([x,y])=>[BigInt(x),1n,BigInt(y)])];
  const seed=new Map;
  function include(P){let best=null;for(const T of tors){const v=op(P,T);if(!v){best='O';break;}const u=[v[0],v[2]].join('/');if(best===null||u<best)best=u;}
    if(best!=='O'&&!seed.has(best))seed.set(best,P);}
  for(const [r,t,y]of known){
    const[x,xd]=R(mid*t+w*r,t),[yn,yd]=R(w*y,t*t),z=root(xd);
    assert(z*z===xd&&z*z*z===yd&&yn*yn===es.reduce((v,e)=>v*(x-e*xd),1n));
    const P=[x,yn,z];include(P);for(const T of tors)for(const h of halves(op(P,T)))if(h)include(h);
  }
  const pool=new Map,original=new Map;let visits=0,words=0;
  function visit(P){words++;for(const t of tors){const z=op(P,t,true);if(!z)continue;visits++;
    const[n,d]=z;if(n>mid*d&&(n-mid*d)%(w*d)===0n){const x=(n-mid*d)/(w*d),y=positive(a,b,c,x);assert(y!==null);original.set(String(x),String(y));}
    if(n<=2n*es[2]*d)continue;const Z=R(n,g*d);if(p*Z[0]>q*(q-p)*Z[1]*Z[1])pool.set(Z.join('/'),Z);
  }}
  const list=[...seed.values()];visit(null);for(let i=0;i<list.length;i++){
    const P=list[i];visit(P);const dup=op(P,P);visit(dup);visit(op(dup,P));
    for(let j=0;j<i;j++){const Q=list[j];for(const s of [Q,invert(Q)]){let M=op(P,s);visit(M);visit(op(dup,s));visit(op(M,s));for(let k=0;k<j;k++){visit(op(M,list[k]));visit(op(M,invert(list[k])));}}}
  }
  const zz=[...pool.values()],origins=new Map;let edges=0,iterations=0,skipped=[];
  for(let i=0;i<zz.length;i++)for(let j=0;j<i;j++){
    const V=zz[i],W=zz[j],d0=common(V,W),d1=common(R(V[0]-p*V[1],V[1]),R(W[0]-p*W[1],W[1]));
    if(d0[0]<=q*d0[1]||d1[0]<=(q-p)*d1[1])continue;edges++;
    const c0=(d0[0]-1n)/(q*d0[1]),c1=(d1[0]-1n)/((q-p)*d1[1]),use=c0<c1;
    const cap=use?c0:c1,dc=use?d0:d1,e=use?0n:p;
    if(cap>1000000n){skipped.push([V.map(String),W.map(String),String(cap)]);continue;}
    for(let k=1n;k<=cap;k++){iterations++;const O=R(dc[0]+e*k*dc[1],dc[1]*k),[v,u]=O;
      const v1=v-p*u,v2=v-q*u;assert(v2>0n);
      const SC=lcm(lcm(v,v1),v2),abc=[SC/v,SC/v1,SC/v2];
      const mark=Z=>{const n=Z[0]*u-v*Z[1],d=Z[1]*SC;return n>0n&&n%d===0n?n/d:0n;};
      if(!mark(V)||!mark(W)||origins.has(O.join('/')))continue;
      const marks=[];for(const Z of zz){const x=mark(Z);if(!x)continue;const Y=abc.reduce((prod,A)=>prod*(1n+A*x),1n),y=root(Y);if(y*y===Y)marks.push([String(x),String(y)]);}
      if(marks.length>=2)origins.set(O.join('/'),{abc:abc.map(String),marks:marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)});
    }
  }
  return{s:s.abc,raw:known.length,sign_torsion_orbits:list.length,words,visits,eligible:zz.length,edges,iterations,skipped,charts:[...origins.values()],original:[...original]};
}
for(let i=0;i<models.length;i++){const r=apply(models[i]);table.push(r);console.log(i,r.sign_torsion_orbits,r.eligible,r.edges,r.original.length,r.charts.reduce((n,z)=>Math.max(n,z.marks.length),0),r.skipped.length);}
writeFileSync('rational-new-groups.json',JSON.stringify(table)+'\n');
