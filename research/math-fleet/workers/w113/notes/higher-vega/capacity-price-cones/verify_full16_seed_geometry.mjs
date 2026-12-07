import {readFileSync} from 'node:fs';
import {physicalAdj,verifySeedForest} from './generate-price-forest.mjs';
function verifyPhysicalSeedGeometry(adj,forest,bank,hull,exceptions){
 const n=16,sites=adj.map((_,i)=>i),NB=adj.map(m=>sites.filter(k=>m>>k&1)),p=BigInt(exceptions.p),q=BigInt(exceptions.q),T=Number(p)/Number(q);
 const stats={seedPoints:0,lines:0,direct:0,patched:0,patchSplits:0,patchLeaves:0,patchDepth:0,hullVertices:hull.length,hullComparisons:0};
 function ck(a,msg){if(!a)throw Error(msg);}
 const sum=v=>v.reduce((s,x)=>s+x,0n),gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const W=[];function collect(t){if(Array.isArray(t)){collect(t[0]);collect(t[1]);}else if(t.w)W.push(t.w.map(BigInt));}for(const root of forest.forest)collect(root.tree);
 ck(W.length===1072&&bank.length===W.length,'physical seed count');stats.seedPoints=W.length;
 const S=W.map(sum);
 function view(v,s,code){ck(Number.isSafeInteger(code)&&code>=0&&code<17*65536,'endpoint code');const m=Math.floor(code/17),j=code%17;ck(j===16||!(m>>j&1),'pivot is full');
 const raw=v.map((x,i)=>2n*x*BigInt(m>>i&1));if(j<n)raw[j]=s-sum(raw);ck(sum(raw)===s&&raw.every((x,i)=>x>=0n&&x<=2n*v[i]),'endpoint is not a physical half');
 const degree=NB.map(ns=>ns.reduce((c,k)=>c+raw[k],0n)),self=raw.reduce((a,x,k)=>a+x*degree[k],0n);
 return {raw,degree,self,diag:8n*p*s*s-q*self,e:Number(self)/(8*Number(s)**2),f:raw.map(x=>Number(x)/(2*Number(s))),d:degree.map(x=>Number(x)/(2*Number(s)))};
 }
 const val=(a,b)=>a.raw.reduce((z,x,k)=>z+x*b.degree[k],0n);
 function controls(a,b,u,v){if(a.diag<0n||b.diag<0n)return false;
 const mixed=8n*p*u*v-q*val(a,b);return mixed>=0n||mixed*mixed<=a.diag*b.diag;}
 const data=W.map((v,i)=>bank[i].map(c=>view(v,S[i],c)));
 let centerNum=0n,centerDen=1n,centerAt=-1;for(let i=0;i<W.length;i++){let best=data[i][0].self;for(const z of data[i])if(z.self<best)best=z.self;
 const den=8n*S[i]*S[i];if(best*centerDen>centerNum*den){centerNum=best;centerDen=den;centerAt=i;}}
 const patched=new Map();for(const [i,j,t] of exceptions.results){ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=j&&j>=0&&i<W.length&&!patched.has(i*W.length+j),'bad exception index');patched.set(i*W.length+j,t);}
 function sub(v,w,s,t,pr,d){stats.patchDepth=Math.max(stats.patchDepth,d);if(Array.isArray(pr)){ck(pr.length===2&&controls(view(v,s,pr[0]),view(w,t,pr[1]),s,t),'invalid segment control');stats.patchLeaves++;return;}
 ck(pr?.left&&pr?.right,'missing half interval');const m=v.map((x,j)=>t*x+s*w[j]),g=m.reduce(gcd,0n),z=m.map(x=>x/g),u=sum(z);stats.patchSplits++;sub(v,z,s,u,pr.left,d+1);sub(z,w,u,t,pr.right,d+1);}
 for(let i=0;i<W.length;i++)for(let j=0;j<=i;j++){stats.lines++;const ex=patched.get(i*W.length+j);if(ex){sub(W[i],W[j],S[i],S[j],ex,0);stats.patched++;continue;}
 let ok=false;for(const a of data[i]){if(a.diag<0n)continue;for(const b of data[j]){if(b.diag<0n)continue;
 let c=0;for(let h=0;h<n;h++)c+=a.f[h]*b.d[h];c/=2;
 if(c>T+1e-12&&(c-T)**2>(T-a.e)*(T-b.e)+1e-14)continue;
 if(controls(a,b,S[i],S[j])){ok=true;break;}
 }if(ok)break;}ck(ok,'uncovered physical segment '+i+','+j);stats.direct++;}
 const use=hull.map(([i,c])=>[i,view(W[i],S[i],c)]);ck(new Set(use.map(x=>x[0])).size===use.length,'duplicate hull source');let hnum=0n,hden=1n;
 for(let i=0;i<use.length;i++)for(let j=0;j<=i;j++){const [u,a]=use[i],[v,b]=use[j],z=val(a,b),den=8n*S[u]*S[v];ck(50n*z<den,'uncontrolled convex hull');if(z*hden>hnum*den){hnum=z;hden=den;}stats.hullComparisons++;}
 const rows=[];for(const [i] of use){let v=W[i].slice();for(const [j,a] of rows){const b=v[j];if(b){v=v.map((x,k)=>a[j]*x-b*a[k]);const h=v.reduce(gcd,0n);if(h>1n)v=v.map(x=>x/h);}}
 const k=v.findIndex(x=>x!==0n);if(k>=0)rows.push([k,v]);if(rows.length===n)break;}ck(rows.length===n,'affine hull does not have full dimension');
 const h=gcd(hnum,hden),c=gcd(centerNum,centerDen);return {...stats,segmentBound:[String(p),String(q)],centerAt,centerBound:[String(centerNum/c),String(centerDen/c)],hullBound:[String(hnum/h),String(hden/h)],affineDimension:rows.length-1};
}
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const key=process.argv[2]||'39-2000',adj=physicalAdj(),forest=read('65535-price-forest.json');verifySeedForest(forest,adj);
const actual=verifyPhysicalSeedGeometry(adj,forest,read('full16-seed-half-options.json'),read('full16-seed-hull.json'),read('full16-seed-segments-'+key+'.json'));
if(JSON.stringify(actual)!==JSON.stringify(read('full16-seed-geometry-'+key+'-replay.json')))throw Error('seed geometry mismatch');
console.log(JSON.stringify(actual,null,2));
