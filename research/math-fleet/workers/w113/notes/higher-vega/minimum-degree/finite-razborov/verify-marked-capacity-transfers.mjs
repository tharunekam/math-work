import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {generators,hull} from './marked-capacity-transfer-geometry.mjs';
const data = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
function verifyAllTransfers(J,raw,packets,generators,hull,decode){
 const check=(v,m)=>{if(!v)throw Error(m)},hard=[417,834,676,360,720],legal=Array.from({length:2048},(_,i)=>i).filter(m=>J.edges.every(([i,j])=>!(m>>i&1)||!(m>>j&1))),V=generators(J),results=[];
 const cfg=[['none',1000,[],[]],['one',1000,[0],[0]],['two',1000,[0,1],[0,1]],['opposite',1400,[0,1,2],[0,2]],['spread',1800,[0,1,3],[0,1,3]]];
 check(legal.length===103&&V.length===104&&raw.length===6&&packets.length===5,'source dimensions');
 for(let i=0;i<11;i++)for(let j=0;j<11;j++)check(J.R.reduce((s,m,k)=>s+((m>>i)&1)*J.ten_times_inverse[k][j],0)===(i===j?10:0),'wrong marked inverse');
 for(const [i,[name,k,allowed,needed]] of cfg.entries()){
  const p=packets[i],b=raw[i],param=10*k+1,D=59*k+3,d=20*k+1;
  check(p.version===1&&p.k===k&&p.case===name&&b.name===name,'incorrect branch');
  check(b.cap.join(',')==='1999,100000'&&b.rows.every(r=>r.kind==='half'),'nonphysical Gram certificate');
  check(b.allowed.join(',')===allowed.map(a=>hard[a]).join(',')&&b.needed.join(',')===needed.map(a=>hard[a]).join(','),'wrong hard availability');
  check(10*D-29*d===param&&20*D-59*d===1&&3*d>D&&65*d>22*D,'false threshold');
  for(const u of V){const c=J.wt.map((w,j)=>BigInt(D*u.den*w+param*u.z[j]));check(c.every(x=>x!==0n)&&c.filter(x=>x<0n).length<=1,'signed capacity degeneracy')}
  const h=hull(J,V,param,D,b.allowed),F=b.needed.length?h.g(h.F,b.needed):h.F;
  const ids=decode(p.vertex_plan_u16le),bytes=decode(p.plan_bytes);
  check(p.vertices===F.length&&ids.length===2*F.length,'wrong vertex-plan count');
  let ptr=0,termCount=0;const plans=[];
  while(ptr<bytes.length){
   const n=bytes[ptr++];check(n>0&&ptr+4*n<=bytes.length,'truncated transfer');
   const plan=[];
   for(let j=0;j<n;j++){const a=legal[bytes[ptr++]],b=legal[bytes[ptr++]],w=bytes[ptr++]+256*bytes[ptr++];check(a!==undefined&&b!==undefined&&w>0,'invalid transfer');plan.push([a,b,w]);}
   check(plan.reduce((s,t)=>s+t[2],0)===10000,'transfer rate');
   plans.push(plan);termCount+=n;
  }
  check(plans.length===p.plans,'wrong recipe count');
  const U=500000000n,used=new Set();let incidenceChecks=0;
  for(let j=0;j<F.length;j++){
   const f=F[j],den=29n*f.D,base=new Map([...J.R.map((m,h)=>[m,f.v[h]]),...f.b]),mass=new Map();
   for(const [m,w] of base){check(w>=0n&&legal.includes(m)&&(!hard.includes(m)||b.allowed.includes(m)),'source capacity');mass.set(m,w*U)}
   check([...base.values()].reduce((x,y)=>x+y,0n)===den,'source normalization');
   const a=ids[2*j]+256*ids[2*j+1];if(a!==65535){check(a<plans.length,'undefined plan');used.add(a);for(const [from,to,units] of plans[a]){const w=BigInt(units)*den;mass.set(from,(mass.get(from)||0n)-w);mass.set(to,(mass.get(to)||0n)+w)}}
   let tv=0n,total=0n; const marks=J.R.map(()=>0n);let av=0n;
   for(const [m,w] of mass){
    check(w>=0n&&(!w||!hard.includes(m)||b.allowed.includes(m)),'destination capacity');total+=w;
    const gain=w-(base.get(m)||0n)*U;if(gain>0n)tv+=gain;
    for(let z=0;z<11;z++)if(m>>z&1)marks[z]+=w;
    for(const g of b.needed)if(!(g&m))av+=w;
   }
   check(total===den*U&&50000n*tv<=total,'destination normalization or total variation');
   check(marks.every(v=>59n*v>=20n*total),'destination marked degree');
   if(b.needed.length)check(59n*av>=20n*BigInt(b.needed.length)*total,'destination hard availability');
   incidenceChecks+=11+(b.needed.length?1:0);
  }
  check(used.size===plans.length,'unused transport plan');
  results.push({name,threshold:[d,D],unclippedByHard:h.F.length,vertices:F.length,plans:plans.length,storedTerms:termCount,incidenceChecks});
 }
 return {closedGlobalCutoff:[28001,82603],closedMarkedCutoff:[36001,106203],maximumVariation:[1,50000],sourceCap:[1999,100000],targetCap:[1,50],vertices:results.reduce((s,r)=>s+r.vertices,0),results};
}
const zipped=readFileSync(new URL('twenty-gram.json.gz.b64',import.meta.url),'utf8');
const gram=JSON.parse(gunzipSync(Buffer.from(zipped.trim(),'base64')));
const names=['none','one','two','opposite','spread'];
const result=verifyAllTransfers(data('verified-jin.json').data,gram,names.map(n=>data('capacity-transfers/'+n+'.json')),generators,hull,s=>Buffer.from(s,'base64'));
assert.deepEqual(result,data('marked-capacity-transfers-replay.json'));
console.log(JSON.stringify(result));
