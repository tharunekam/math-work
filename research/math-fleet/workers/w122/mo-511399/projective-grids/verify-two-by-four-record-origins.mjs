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
function fourTorsionSearch(field,radius) {
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 const rat=(n,d=1n)=>{if(!d)throw Error('infinite fraction');if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];};
 const parse=s=>{let [n,d='1']=s.replace(/\s/g,'').split('/');return rat(BigInt(n),BigInt(d));};
 const plusR=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);const times=(a,k)=>rat(a[0]*k,a[1]);
 function root(x){if(x<2n)return x;let s=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let t=(s+x/s)/2n;if(t>=s)return s;s=t;}}
 const a1=field.lhs.includes('xy')?1n:0n,a3=field.lhs.endsWith('+y')?1n:0n;
 function point(values){let [x,y]=values.map(parse);y=plusR(times(y,8n),plusR(times(x,4n*a1),[4n*a3,1n]));x=times(x,4n);const d=root(x[1]);if(d*d!==x[1]||d**3n!==y[1])throw Error('point denominator');return [x[0],y[0],d];}
 const tor=field.tor.map(point),rs=tor.filter(t=>t[1]===0n).map(g=>{if(g[2]!==1n)throw Error('torsion root denominator');return g[0]}).sort((a,b)=>a<b?-1:1);
 if(rs.length===2&&tor.length===6){const [x,y,z]=tor.find(t=>t[1]!==0n),z2=z*z,den=(x-rs[0]*z2)*(x-rs[1]*z2);if(!den||y*y%den||(x-y*y/den)%z2)throw Error('unresolved omitted root');rs.push((x-y*y/den)/z2);rs.sort((a,b)=>a<b?-1:1);}
 if(rs.length!==3||!([6,7].includes(tor.length)))throw Error('full torsion');
 const gs=field.gen.map(point),A=-rs.reduce((s,v)=>s+v,0n),B=rs[0]*rs[1]+rs[1]*rs[2]+rs[0]*rs[2];
 function check(P){if(P&&P[1]**2n!==rs.reduce((s,r)=>s*(P[0]-r*P[2]**2n),1n))throw Error('point identity');}
 for(const P of [...tor,...gs])check(P);
 function norm(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),h=root(g);if(h*h!==g||y%(g*h)||z%h)throw Error('weighted gcd');return [x/g,y/(g*h),z/h];}
 function add(P,Q){if(!P||!Q)return P||Q;const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let n,h,X,Y,Z;
   if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);Y=n*(x*h*h-X)-y*h*h*h;}
   else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);Y=n*(U*h*h-X)-S*h*h*h;}
   return norm(X,Y,Z);
 }
 const T=tor.find(t=>t[1]);const twoT=add(T,T);if(!twoT||twoT[1]!==0n)throw Error('order four');
 const coset=[T,...rs.map(r=>add(T,[r,0n,1n]))];
 for(const R of tor.filter(P=>P[1]!==0n))if(!coset.some(Q=>Q[0]*R[2]**2n===R[0]*Q[2]**2n&&Q[1]*R[2]**3n===R[1]*Q[2]**3n))throw Error('torsion coset');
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
 function rec(P,remaining,start){if(!pass)words++;base(P);base(add(P,T));for(let i=start;i<gs.length;i++){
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
async function verify(directory) {
 const receipt=JSON.parse(readFileSync(new URL('./two-by-four-record-origins.json',import.meta.url),'utf8'));
 const sources=[];
 for(const table of receipt.tables) {
  let bytes;
  if(directory)bytes=readFileSync(join(directory,table.name));
  else {
   const res=await fetch('https://raw.githubusercontent.com/dujella/dujella.github.io/'+receipt.sourceCommit+'/tors/'+table.name);
   if(!res.ok)throw Error('Published table unavailable');
   bytes=Buffer.from(await res.arrayBuffer());
  }
  assert.equal(bytes.length,table.bytes);
  const hash=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
  assert.equal(hash,table.gitBlob);
  sources.push(...recordTable(bytes.toString('utf8')));
 }
 const rows=sources.map((curve,index)=>({index,...fourTorsionSearch(curve,curve.gen.length<=8?6:5)}));
 assert.deepEqual(rows,receipt.rows);
 const stats={curves:rows.length,generators:rows.reduce((n,r)=>n+r.rank,0),groupWords:rows.reduce((n,r)=>n+r.words,0),
  positiveAbscissasCounted:rows.reduce((n,r)=>n+r.positiveAbscissasCounted,0),eligibleOrigins:rows.reduce((n,r)=>n+r.eligible,0),max:Math.max(...rows.map(r=>r.maximumInputs))};
 assert.deepEqual(stats,receipt.stats);
 console.log(JSON.stringify(stats));
}
if(import.meta.url===pathToFileURL(process.argv[1]).href)await verify(process.argv[2]);
