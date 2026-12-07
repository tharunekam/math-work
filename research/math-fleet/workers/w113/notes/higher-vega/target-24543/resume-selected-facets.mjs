import assert from 'node:assert/strict';
import {existsSync,mkdirSync,readFileSync,renameSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';
import {rootSharpPolicies} from './sharp-price-menu.mjs';
import {quickPriceCone} from './sharp-repaired-price.mjs';
import {priceByEdgeSubdivision} from './price-edge-subdivision.mjs';
import {makeCornerOracle} from './active-corner-price.mjs';

const [sourceFile,dest,depthText='1',chunkText='4']=process.argv.slice(2);
const depth=Number(depthText),chunk=Number(chunkText);
assert.ok(sourceFile&&dest&&Number.isInteger(depth)&&depth>=0&&Number.isInteger(chunk)&&chunk>0);
mkdirSync(dest,{recursive:true});
const read=path=>JSON.parse(readFileSync(path,'utf8'));
const seed=read(new URL('price-forest.json',import.meta.url));
const A=physicalAdj(),P=weightPoly(A,24543),B=blocks(P,A);
let tree=read(sourceFile);
const checkpoint=join(dest,'root-'+tree.index+'.json');
if(existsSync(checkpoint))tree=read(checkpoint);
const code=seed.orbits[tree.index];
assert.deepEqual([tree.I,tree.U],[code>>13,code%8192]);
verifySeedForest(seed,A);
const {sharpPolicies}=rootSharpPolicies(A,P,tree.I,tree.U);
const bankFile=process.env.W113_PRICE_BANK;
const seedLimit=Number(process.env.W113_PRICE_BANK_LIMIT||400);
const edgeDepth=Number(process.env.W113_PRICE_EDGE_DEPTH||0);
const physicalRounds=Number(process.env.W113_PRICE_CORNER_ROUNDS||0);
assert.ok(Number.isSafeInteger(physicalRounds)&&physicalRounds>=0);
assert.ok(Number.isSafeInteger(seedLimit)&&seedLimit>=0&&Number.isSafeInteger(edgeDepth)&&edgeDepth>=0);
let seedPolicies=null;
if(bankFile){
 const bank=read(bankFile),ordered=[...(bank.owners[String(tree.I)]||[]),...bank.all.slice(0,seedLimit)];
 seedPolicies=[...new Map(ordered.map(row=>[row.slice(0,3).join(','),row.slice(0,3)])).values()];
 assert.ok(seedPolicies.length);
}
const maxCorners=Number(process.env.W113_PRICE_MAX_CORNERS||Infinity);
assert.ok(maxCorners>0);

const extra=B.owner(tree.I).concat(B.choices(tree.I,1,10).map(([v,r])=>v&tree.U?r:r.map(x=>-x)),B.fail(tree.I,tree.U));
const limit=tree.geometry_limit||5000;
assert.ok(Number.isSafeInteger(limit)&&limit>=5000&&limit<=32000);
const {vertices:V}=clipPoly(P,B.base,extra,limit);
assert.ok(V);
const rows=B.base.concat(extra),queue=[];
function collect(rec,face,anchors,path,remaining,parent,key){
 if(rec.terms)return;
 if(rec.bisect){
   const complete=n=>Boolean(n.terms)||(Boolean(n.bisect)&&complete(n.left)&&complete(n.right));
   assert.ok(complete(rec),'resuming an incomplete synthetic subdivision requires its own corner order');
   return;
 }
 if(rec.pending){if(rec.n===undefined)rec.n=face.length+anchors.length;assert.equal(rec.n,face.length+anchors.length);queue.push({rec,face,anchors,path,remaining,parent,key});return;}
 if(!Number.isInteger(rec.pull)||!Array.isArray(rec.children))throw Error('unrecognized prior tree shape');
 const facets=faceFacets(V,rows,face);
 for(const child of rec.children){
   const f=facets.find(([r])=>r===child.row);assert.ok(f);
   collect(child.tree,f[1],[...anchors,rec.pull],[...path,child.row],remaining,child,'tree');
 }
}
const holder={tree};collect(tree,V.map((_,j)=>j),[],[],depth,holder,'tree');
const requestedPath=process.env.W113_PRICE_FACE;
if(requestedPath!==undefined){
 const matched=queue.filter(work=>work.path.join(',')===requestedPath);
 assert.equal(matched.length,1,'requested open face does not occur exactly once');
 queue.splice(0,queue.length,...matched);
}
queue.sort((a,b)=>a.rec.n-b.rec.n);
function save(){
 const receipt=verifyHardPricePacket({mask:24543,allowPending:true,cores:[tree]},P,seed,A,{[code]:V});
 for(const [file,record] of [[checkpoint,tree],[join(dest,'receipt-'+tree.index+'.json'),receipt]]){
   const temp=file+'.'+process.pid+'.tmp';
   writeFileSync(temp,JSON.stringify(record)+'\n');renameSync(temp,file);
 }
 console.log(JSON.stringify({index:tree.index,...receipt})); return receipt;
}
let dirty=0;
for(let at=0;at<queue.length;at++){
 const {rec,face,anchors,path,remaining,parent,key}=queue[at],idx=anchors.concat(face);
 if(idx.length>maxCorners)continue;
 const chart={sites:P.sites,vertices:idx.map(k=>V[k])};
 const pricing={extended:true,sharpPolicies,seedPolicies};
 let result=edgeDepth?priceByEdgeSubdivision(A,chart,{...pricing,maxDepth:edgeDepth}):quickPriceCone(A,chart,pricing);
 if(!result&&physicalRounds)result=quickPriceCone(A,chart,{...pricing,activeColumnOracle:makeCornerOracle({rounds:physicalRounds,starts:4,sweeps:5})});
 if(result){
   if(parent===holder){delete tree.pending;delete tree.n;Object.assign(tree,result);}else parent[key]=result;
   dirty++;if(dirty>=chunk){save();dirty=0;}continue;
 }
 if(!remaining)continue;
 const facets=faceFacets(V,rows,face);
 let pull=-1,best=Infinity;
 for(const i of face){
   const opposite=facets.filter(([,v])=>!v.includes(i));if(!opposite.length)continue;
   const score=opposite.reduce((v,[,f])=>v+((anchors.length+1+f.length)/idx.length)**2.15,0)+.018*opposite.length;
   if(score<best){best=score;pull=i;}
 }
 if(pull<0)continue;
 const children=facets.filter(([,v])=>!v.includes(pull)).map(([row,f])=>({row,tree:{n:anchors.length+1+f.length,pending:true}}));
 const branch={pull,children};
 if(parent===holder){delete tree.pending;delete tree.n;Object.assign(tree,branch);}else parent[key]=branch;
 for(const c of children){
   const [,f]=facets.find(([r])=>r===c.row);
   collect(c.tree,f,[...anchors,pull],[...path,c.row],remaining-1,c,'tree');
 }
}
save();

