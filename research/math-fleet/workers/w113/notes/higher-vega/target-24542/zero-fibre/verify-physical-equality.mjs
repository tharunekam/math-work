import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {physicalAdj} from '../../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from '../../target-24543/weighted-pentagon-menu.mjs';
import {diagonalEquality,schurEqualityDirections} from '../../target-24543/signed-contact-contraction.mjs';
const json=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const blob=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const expected=json('physical-equality-receipts.json'),data=json('supplementary-prices.json');
const A=physicalAdj(),small=json('../../capacity-price-cones/24542-price-forest.json'),large=json('../../target-24543/price-forest.json');
const file=new URL('../verify_price_checkpoint.mjs',import.meta.url),source=readFileSync(file,'utf8');
assert.equal(createHash('sha256').update(source).digest('hex'),'d291c4f3c746aa918c4bd33254e28cbf9baaa703116d79833a5b4cd9cef6bc2b');
assert.equal(blob(readFileSync(new URL('../../../../release/all-weightings/Vega13-equality.md',import.meta.url))),'64e92b6e300ca963f58f6c3ecfdf475ed98369f5');
const pivot="ck(!J.length||d>0n,'zero pivot with negative neighbor');",leaf='stats.terms+=terms.length;';
assert.equal(source.split(pivot).length,2);assert.equal(source.split(leaf).length,2);
const observed=source.replace(pivot,pivot+'pack.pivot(rec,i,d,J.map(j=>[j,matrix[i][j]]));')
 .replace(leaf,'pack.observe(V,terms,rec,B,matrix);'+leaf)
 .replace(/from\s*(['"])(\.[^'"]+)\1/g,(_,quote,path)=>'from '+JSON.stringify(new URL(path,file).href));
const tmp=mkdtempSync(join(tmpdir(),'original-zero-face-')),mod=join(tmp,'observer.mjs');let stock;
try{writeFileSync(mod,observed);({verifyHardPricePacket:stock}=await import(pathToFileURL(mod).href));}finally{rmSync(tmp,{recursive:true,force:true});}
function originalCharts(root,seed){
 const steps=new Map(),charts=[];
function recordPivot(rec,i,d,links){if(!steps.has(rec))steps.set(rec,[]);steps.get(rec).push({i,d,links});}
function observe(V,T,rec,B,matrix){
 if(rec.method==='nonnegative-schur'){
  charts.push(schurEqualityDirections(V,steps.get(rec),matrix,T,B.nb,pentagonParts));return;
 }
 if(rec.method==='diagonal-dominance'){charts.push(diagonalEquality(V,T,rec,B,pentagonParts));return;}
 assert.ok(!rec.method);
 const S=V.map(v=>v.reduce((a,b)=>a+b,0)),W=T.reduce((a,t)=>a+t.a,0n);
 const gap=(i,j)=>4n*W*BigInt(S[i])*BigInt(S[j])-25n*T.reduce((s,t)=>
    s+t.a*BigInt(t.Y[i].reduce((a,x,k)=>a+x*t.D[j][k],0)),0n);
 const keep=S.flatMap((_,i)=>gap(i,i)===0n?[i]:[]),contacts=[];
 for(let i=0;i<keep.length;i++)for(let j=0;j<i;j++)if(gap(keep[i],keep[j])===0n)contacts.push([i,j]);
 const vertices=keep.map(i=>V[i]),nonbalanced=vertices.flatMap((v,i)=>pentagonParts(v,B.nb)?[]:[i]);
 charts.push({kind:'entry',size:V.length,vertices,nonbalanced,contacts});
}

 const receipt=stock({mask:seed.target,cores:[root],pivot:recordPivot,observe},weightPoly(A,seed.target),seed,A);
 return {charts,receipt};
}
function zeroFace(c){
 const keep=c.vertices.flatMap((v,i)=>v[0]===0?[i]:[]),M=new Map(keep.map((i,k)=>[i,k]));
 return {kind:c.kind,vertices:keep.map(i=>c.vertices[i].slice(1)),contacts:c.contacts.filter(([i,j])=>M.has(i)&&M.has(j)).map(([i,j])=>[M.get(i),M.get(j)])};
}
function physicalCliques(c) {
  const n=c.vertices.length,nb=Array(n).fill(0n);
  for(const [i,j] of c.contacts){assert.ok(0<=j&&j<i&&i<n);nb[i]|=1n<<BigInt(j);nb[j]|=1n<<BigInt(i);}
  const index=b=>b.toString(2).length-1;
  const count=b=>{let c=0;while(b){b&=b-1n;c++;}return c;};
  const result=[];
  function visit(R,P,X){
    if(!P&&!X){result.push(R);return;}
    let pivot=-1,score=-1;
    for(let b=P|X;b;b&=b-1n){const i=index(b&-b),k=count(P&nb[i]);if(k>score){pivot=i;score=k;}}
    for(let b=P&~nb[pivot];b;b&=b-1n){const bit=b&-b,i=index(bit);visit(R.concat(i),P&nb[i],X&nb[i]);P&=~bit;X|=bit;}
  }
  visit([],(1n<<BigInt(n))-1n,0n);return result;
}
function firstHom(sites,A,T){
 const n=sites.length,all=(1<<T.length)-1,p=sites.map(()=>-1),edge=sites.map(i=>sites.map(j=>A[i]>>j&1));
 const count=t=>{let k=0;while(t){t&=t-1;k++;}return k;};
 function rec(dom,d){if(d===n)return p.slice();let j=-1,best=1e9;
  for(let k=0;k<n;k++)if(p[k]<0){const score=60*count(dom[k])-edge[k].reduce((a,b,i)=>a+(p[i]<0?b:0),0);if(score<best){best=score;j=k;}}
  for(let q=dom[j];q;q&=q-1){const i=31-Math.clz32(q&-q),z=dom.slice();let ok=true;
   for(let k=0;k<n;k++)if(p[k]<0&&edge[j][k]){z[k]&=T[i];if(!z[k]){ok=false;break;}}
   if(ok){p[j]=i;const answer=rec(z,d+1);if(answer)return answer;p[j]=-1;}}
  return null;
 }
 return rec(sites.map(()=>all),0);
}
function ruleTable(V,nb,[I,J,style]) {
 assert.ok(style===0||style===1);const n=nb.length,indices=nb.map((_,i)=>i);
 const mass=(v,m)=>v.reduce((s,x,i)=>s+x*(m>>i&1),0);
 return V.map(v=>{const S=v.reduce((a,b)=>a+b,0),y=v.map((x,j)=>2*x*(I>>j&1));let left=S-y.reduce((a,b)=>a+b,0);assert.ok(left>=0);
  const order=indices.filter(j=>J>>j&1).sort((a,b)=>mass(v,nb[a]&I)-mass(v,nb[b]&I)||(style?b-a:a-b));
  for(const j of order){const z=Math.min(left,2*v[j]);y[j]=z;left-=z;}
  while(left>0){const j=indices.filter(k=>y[k]<2*v[k]).sort((a,b)=>mass(y,nb[a])-mass(y,nb[b])||(style?b-a:a-b))[0];const z=Math.min(left,2*v[j]-y[j]);y[j]+=z;left-=z;}
  return y;
 });
}
function singletonHalf(v,nb){
 const S=v.reduce((a,b)=>a+b,0),N=1<<v.length,mass=new Int32Array(N),energy=new Int32Array(N);
 for(let mask=0;mask<N;mask++){if(mask){const i=31-Math.clz32(mask&-mask),prev=mask&(mask-1);mass[mask]=mass[prev]+v[i];energy[mask]=energy[prev]+v[i]*mass[prev&nb[i]];}
 const r=S-2*mass[mask];if(r<0)continue;for(let j=0;j<=v.length;j++){if(j===v.length?r!==0:r<=0||(mask>>j&1)||r>=2*v[j])continue;
  const cost=4*energy[mask]+(j<v.length?2*r*mass[mask&nb[j]]:0);
  if(50*cost<4*S*S)return v.map((x,k)=>k===j?r:2*x*(mask>>k&1));
 }}
 throw Error('singleton lacks strict half');
}
function checkEqualityCases(charts,root,sites,A,T,ruleMap){
 const nb=sites.map(i=>sites.reduce((a,j,k)=>a+((A[i]>>j&1)<<k),0)),edges=[];
 for(let i=0;i<12;i++)for(let j=0;j<i;j++)if(nb[i]>>j&1)edges.push([j,i]);assert.equal(edges.length,24);
 const cache=new Map(),maps=new Map(),certs=new Map();const sum=v=>v.reduce((a,b)=>a+BigInt(b),0n);
 function physical(v,y){assert.ok(y.length===v.length&&y.every((a,i)=>Number.isSafeInteger(a)&&a>=0&&a<=2*v[i]));assert.equal(sum(v),sum(y));}
 function gap(v,w,y,z){return 4n*sum(v)*sum(w)-25n*edges.reduce((a,[i,j])=>a+BigInt(y[i])*BigInt(z[j])+BigInt(y[j])*BigInt(z[i]),0n);}
 const stats={charts:charts.length,top:0,empty:0,hom:0,strict:0,price:0,endpoints:0,controls:0};
 function cases(W,key){
  if(!W.length){stats.empty++;return;}
  const ids=sites.filter((_,j)=>W.some(v=>v[j])),mask=ids.reduce((a,i)=>a|(1<<i),0);
  if(!cache.has(mask))cache.set(mask,firstHom(ids,A,T));
  const h=cache.get(mask);
  if(h){for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++)if(A[ids[i]]>>ids[j]&1)assert.ok(T[h[i]]>>h[j]&1);maps.set(mask,h);stats.hom++;return;}
  if(W.length===1){const y=singletonHalf(W[0],nb);physical(W[0],y);assert.ok(gap(W[0],W[0],y,y)>0n);certs.set(key,{half:y});stats.strict++;return;}
  const rule=ruleMap[key];assert.ok(rule,'missing price at '+key);const E=ruleTable(W,nb,rule),use=[],contacts=[];
  E.forEach((y,i)=>physical(W[i],y));stats.price++;stats.endpoints+=W.length;
  for(let i=0;i<W.length;i++)for(let j=0;j<=i;j++){const v=gap(W[i],W[j],E[i],E[j]);assert.ok(v>=0n,key+" negative "+i+" "+j);if(i===j&&v===0n)use.push(i);stats.controls++;}
  for(let i=0;i<use.length;i++)for(let j=0;j<i;j++){const a=use[i],b=use[j];if(gap(W[a],W[b],E[a],E[b])===0n)contacts.push([i,j]);}
  certs.set(key,{rule});
  const V=use.map(i=>W[i]);for(const[j,J]of physicalCliques({vertices:V,contacts}).entries())cases(J.map(i=>V[i]),key+'/'+j);
 }
 for(const[i,c]of charts.entries()){assert.equal(c.kind,'entry');for(const[j,J]of physicalCliques(c).entries()){stats.top++;cases(J.map(k=>c.vertices[k]),root+'/'+i+'/'+j);}}
 return {stats,maps:Object.fromEntries(maps),extras:Object.fromEntries(certs)};
}
const lower=Number(process.argv[2]);assert.ok(process.argv.length===3&&Object.hasOwn(expected,lower),'Supply a registered lower index.');
const high=lower===10?16:lower===86?223:null,id=high??lower,seed=high===null?small:large;
const root=high!==null?json('../../target-24543/checkpoints/root-'+id+'.json'):lower===92?json('../price-cones-second.json').cores.find(t=>t.index===92):json('../checkpoints/root-'+id+'.json');
assert.equal(root.I*2**seed.sites.length+root.U,seed.orbits[id]);
assert.equal(blob(Buffer.from(JSON.stringify(root)+'\n')),expected[lower].source_blob);
if(high!==null){
 const face=json('zero-face-certificates.json').find(x=>x.i===lower&&x.k===0);
 assert.deepEqual(face.p.map(p=>[p.h,p.cut]),[[high,null]]);assert.deepEqual(large.sites.slice(1),small.sites);
}
const {charts,receipt}=originalCharts(root,seed);assert.deepEqual(receipt,expected[lower].stock);
const result=checkEqualityCases(high===null?charts:charts.map(zeroFace),lower,small.sites,A,[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392],data.rules);
assert.deepEqual(result.stats,expected[lower].stats);
for(const [key,image] of Object.entries(data.maximal_support_maps)){
 const ids=small.sites.filter(i=>Number(key)>>i&1),T=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
 assert.equal(image.length,ids.length);assert.ok(image.every(j=>Number.isInteger(j)&&j>=0&&j<13));
 for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++)if(A[ids[i]]>>ids[j]&1)assert.ok(T[image[i]]>>image[j]&1);
}
for(const [key,p]of Object.entries(result.maps)){
 const mask=Number(key);assert.ok(Object.keys(data.maximal_support_maps).some(m=>(Number(m)&mask)===mask));
}
console.log(JSON.stringify({lower,source_index:id,source_mask:seed.target,stock:receipt,equality:result.stats}));
