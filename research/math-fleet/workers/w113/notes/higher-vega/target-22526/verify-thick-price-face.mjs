import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {deepStrictEqual,ok} from 'node:assert';
import {originalRegion} from './refine-central-region.mjs';
import {faceFacets} from './replay-price-faces.mjs';
import {pyramidRows} from './linear-price-hulls.mjs';
import {clipPoly} from './replay-positive-cones.mjs';

const read=name=>fs.readFileSync(new URL(name,import.meta.url));
const sha=data=>createHash('sha256').update(data).digest('hex');
export function verifyThickPriceFace(p){
deepStrictEqual([p.mask,p.owner,p.thick_floor,p.thick_source_commit],[22526,668,[19,115],'ab193554dc168e53c14ac59281f02310ee8cff73']);
const parent=p.parent, packed=Buffer.from(read(parent.file).toString().trim(),'base64');
deepStrictEqual(sha(packed),parent.compressed_sha256);
const raw=spawnSync('xz',['-dc'],{input:packed,maxBuffer:64*1024*1024});
deepStrictEqual(raw.status,0);deepStrictEqual(sha(raw.stdout),parent.packet_sha256);
const original=JSON.parse(raw.stdout);
deepStrictEqual([original.mask,original.I,original.U,original.path],[22526,668,p.flag,parent.route]);
const ctx=originalRegion(p.flag,parent.route);
let F=ctx.F,P=ctx.P,node=original.tree;
for(const label of p.route){
 const source=faceFacets(ctx.V,ctx.rows,F).find(([j])=>j===label);
 ok(source&&!source[1].includes(node.pull));P=P.concat(node.pull);F=source[1];
 node=node.children.find(([j])=>j===label)[1];
}
ok(node.pending,'the original packet must leave this source face open');
const W=P.concat(F).map(i=>ctx.V[i]),H=pyramidRows(ctx.V,F,P,ctx.rows,faceFacets);
const sum=row=>row.reduce((a,b)=>a+b,0);
const dot=(a,b)=>a.reduce((z,v,i)=>z+v*b[i],0);
const sites=ctx.p.sites;
const adj=sites.map(i=>sites.map(j=>(ctx.adj[i]>>j)&1));
const stats={root_generators:W.length,thick:[],portfolios:[],polarizations:0};
const lt=(a,b)=>{for(let k=0;k<a.length;k++)if(a[k]!==b[k])return a[k]-b[k];return 0;};
const gcd=(a,b)=> b===0n?a:gcd(b,a%b);
const allRegions=[];
function check(tree,vertices,rows){
 const masses=vertices.map(sum);
 if(tree.cut){
  ok(tree.cut.length===sites.length&&tree.cut.every(Number.isSafeInteger));
  const sig=vertices.map(v=>dot(v,tree.cut));ok(Math.min(...sig)<0&&Math.max(...sig)>0,'redundant split');
  for(const [label,sign] of [['negative',-1],['positive',1]]){
   const r=tree.cut.map(z=>sign*z);
   const result=clipPoly({sites,vertices},rows,[r],25000);
   ok(result.vertices?.length,'could not reconstruct the closed halfspace');
   check(tree[label],result.vertices.sort(lt),rows.concat([r]));
  }
  return;
 }
 if(tree.thick){
  const classes=tree.thick;
  ok(classes.length===5&&classes.every(m=>Number.isInteger(m)&&m>0&&m<4096));
  for(let a=0;a<5;a++)for(let b=0;b<5;b++){
   if(a!==b)ok(!(classes[a]&classes[b]));
   for(let i=0;i<12;i++)if(classes[a]>>i&1)for(let j=0;j<12;j++)if(classes[b]>>j&1)
    deepStrictEqual(adj[i][j],Number([1,4].includes((a-b+5)%5)));
  }
  const floor=classes.map(m=>vertices.every((v,i)=>115*v.reduce((z,v,j)=>z+v*((m>>j)&1),0)>=19*masses[i]));
  ok(floor.every(Boolean));allRegions.push({type:'thick',classes,vertices,rows});stats.thick.push({classes,ray_count:vertices.length});return;
 }
 deepStrictEqual(tree.n,vertices.length);
 const n=vertices.length,Q=Array.from({length:n},()=>Array(n).fill(0n));
 let total=0n;ok(tree.terms.length>0);
 for(const term of tree.terms){
  ok(term.kind==='physical'&&/^[1-9][0-9]*$/.test(term.weight)&&term.endpoint.length===n);
  const weight=BigInt(term.weight);total+=weight;
  const Y=vertices.map((v,i)=>{
   const code=term.endpoint[i],m=Math.floor(code/13),k=code%13;
   ok(Number.isSafeInteger(code)&&code>=0&&m<4096&&!(m>>k&1));
   const y=v.map((t,j)=>2*t*((m>>j)&1));if(k<12)y[k]=masses[i]-sum(y);
   ok(sum(y)===masses[i]&&y.every((t,j)=>t>=0&&t<=2*v[j]));
   return y.map(BigInt);
  });
  const D=Y.map(y=>adj.map(row=>row.reduce((z,v,j)=>z+BigInt(v)*y[j],0n)));
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++)Q[i][j]+=weight*Y[i].reduce((c,t,k)=>c+t*D[j][k],0n);
 }
 let best=[0n,1n];
 for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
  const a=Q[i][j],b=8n*total*BigInt(masses[i])*BigInt(masses[j]);
  ok(50n*a<=b,'original half energy exceeds target');
  if(a*best[1]>b*best[0])best=[a,b];
 }
 const tightSelf=vertices.filter((v,i)=>50n*Q[i][i]===8n*total*BigInt(masses[i])**2n);
 const selfOnThreshold=tightSelf.every(v=>5*v.reduce((z,a,j)=>z+a*((668>>j)&1),0)===2*sum(v));
 allRegions.push({type:'physical',strict:50n*best[0]<best[1],classified:selfOnThreshold,rows,tightSelf});
 const g=gcd(...best);stats.portfolios.push({ray_count:n,terms:tree.terms.length,max_unordered:best.map(z=>String(z/g)).join('/')});
 stats.polarizations+=n*(n+1)/2;
}
check(p.tree,W,H);
const value=(v,group)=>115*v.reduce((z,x,j)=>z+x*((group>>j)&1),0)-19*sum(v);
const faceRays=(vertices,rows,cut)=>{
 const signed=vertices.map(v=>dot(v,cut));
 if(Math.min(...signed)>=0)return vertices;
 if(Math.max(...signed)<0)return [];
 const result=clipPoly({sites,vertices},rows,[cut],25000);
 ok(result.vertices?.length);return result.vertices.sort(lt);
};
const groupCut=group=>sites.map((_,j)=>115*((group>>j)&1)-19);
const verifiedPatches=[];
for(const patch of (p.exposed_face_patches||[])){
 const match=allRegions.filter(r=>r.type==='thick' && JSON.stringify(r.classes)===JSON.stringify(patch.classes));
 deepStrictEqual(match.length,1);
 const r=match[0],g=groupCut(patch.group);
 ok(r.classes.includes(patch.group));
 let vertices=r.vertices.filter(v=>dot(v,g)===0).sort(lt),rows=r.rows.concat([g.map(x=>-x)]);
 for(const cut of patch.cuts){
  ok(cut.length===12 && cut.every(Number.isSafeInteger));
  vertices=faceRays(vertices,rows,cut);rows=rows.concat([cut]);
 }
 deepStrictEqual(sha(Buffer.from(JSON.stringify(vertices))),patch.generator_sha256);
 check(patch.proof,vertices,rows);
 ok(allRegions[allRegions.length-1].classified);
 verifiedPatches.push({group:patch.group,rays:vertices.length,generator_sha256:patch.generator_sha256,possible_equality_generators:allRegions.at(-1).tightSelf});
}
if(verifiedPatches.length)stats.exposed_face_patches=verifiedPatches;
function coveredByStrictLeaves(vertices,rows,candidates){
 const pending=[];
 for(const candidate of candidates){
  const crossing=[];
  let possible=true;
  for(const row of candidate){
   const vals=vertices.map(v=>dot(v,row)),lo=Math.min(...vals),hi=Math.max(...vals);
   if(hi<0){possible=false;break;}
   if(lo<0)crossing.push([row,hi]);
  }
  if(!possible)continue;
  if(!crossing.length)return true;
  pending.push(crossing);
 }
 for(const candidate of pending)for(const [cut,hi] of candidate){
  if(hi<=0)continue;
  const opposite=cut.map(x=>-x);
  return [cut,opposite].every(s=>coveredByStrictLeaves(faceRays(vertices,rows,s),rows.concat([s]),candidates));
 }
 return false;
}
const boundaries=[];
for(const region of allRegions.filter(x=>x.type==='thick')){
 for(const group of region.classes){
  const F=region.vertices.filter(v=>value(v,group)===0);
  if(!F.length)continue;
  const numeric = allRegions.findIndex(x=>x.strict && F.every(v=>x.rows.every(row=>dot(row,v)>=0)));
  const atThreshold = F.every(v=>5*v.reduce((s,x,j)=>s+x*((668>>j)&1),0)===2*sum(v));
  const stronger=allRegions.findIndex(x=>x.type==='thick' && F.every(v=>x.classes.every(g=>value(v,g)>0)));
  const report={group,rays:F.length,numeric,atThreshold,stronger};
  if(p.exposed_face_patches && numeric<0 && !atThreshold && stronger<0){
   const g=groupCut(group);
   report.numericUnion=coveredByStrictLeaves(F,region.rows.concat([g.map(x=>-x)]),
    allRegions.filter(r=>r.classified).map(r=>r.rows.slice(H.length)));
  }
  boundaries.push(report);
 }
}
stats.thick_endpoint_faces=boundaries;
stats.equality_classification=(p.exposed_face_patches ? allRegions.filter(r=>r.type==='physical').every(r=>r.classified) : stats.portfolios.every(k=>{
 const [a,b]=k.max_unordered.split('/').map(BigInt);return 50n*a<b;
})) && boundaries.every(r=>r.numeric>=0 || r.atThreshold || r.stronger>=0 || r.numericUnion===true);
return stats;
}
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
 const p=JSON.parse(process.argv[2]==='-' ? fs.readFileSync(0,'utf8') : read(process.argv[2] || 'thick-core-price-face.json'));
 console.log(JSON.stringify(verifyThickPriceFace(p),null,2));
}

