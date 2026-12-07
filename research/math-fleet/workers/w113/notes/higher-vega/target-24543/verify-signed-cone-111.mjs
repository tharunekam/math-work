import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';
import {verifyExclusions} from './verify-physical-equality-contact.mjs';
import {boundaryChecks} from './physical-support-and-contact.mjs';
import {diagonalEquality,schurEqualityDirections} from './signed-contact-contraction.mjs';

const get=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const root=get('checkpoints/root-111.json'),seed=get('price-forest.json'),caseFile=get('signed-cone-111-rigidity.json');
const original=new URL('../target-24542/verify_price_checkpoint.mjs',import.meta.url),source=readFileSync(original,'utf8');
assert.equal(createHash('sha256').update(source).digest('hex'),'d291c4f3c746aa918c4bd33254e28cbf9baaa703116d79833a5b4cd9cef6bc2b');
const pivot="ck(!J.length||d>0n,'zero pivot with negative neighbor');",leaf='stats.terms+=terms.length;';
assert.equal(source.split(pivot).length,2);assert.equal(source.split(leaf).length,2);
const observed=source.replace(pivot,pivot+'pack.pivot(rec,i,d,J.map(j=>[j,matrix[i][j]]));')
  .replace(leaf,'pack.observe(V,terms,rec,B,matrix);'+leaf)
  .replace(/from\s*(['"])(\.[^'"]+)\1/g,(_,quote,path)=>'from '+JSON.stringify(new URL(path,original).href));
const tmp=mkdtempSync(join(tmpdir(),'w113-signed-cone-')),mod=join(tmp,'observer.mjs');
let stock;try{writeFileSync(mod,observed);({verifyHardPricePacket:stock}=await import(pathToFileURL(mod).href));}finally{rmSync(tmp,{recursive:true,force:true});}
const A=physicalAdj(),P=weightPoly(A,24543),steps=new Map(),charts=[];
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
const verdict=stock({mask:24543,cores:[root],pivot:recordPivot,observe},P,seed,A);
assert.deepEqual(verdict,caseFile.stock_receipt);
const totals=verifyExclusions(charts,caseFile.proof,root.I);
assert.deepEqual(totals,caseFile.verified);
for(const row of caseFile.summary){
 const c=charts[row.chart];
 assert.deepEqual([c.size,c.vertices.length,c.contacts.length,c.nonbalanced.length],
  [row.original_rays,row.active_directions,row.zero_pairs,row.nonpentagons]);
 if(row.signed)assert.deepEqual(c.signed,row.signed);
 if(row.schur)assert.deepEqual(c.schur,row.schur);
}
const signed=charts.filter(c=>c.signed||c.schur);assert.equal(signed.length,2);
assert.deepEqual(signed[0].vertices.map(v=>v.join(',')).sort(),signed[1].vertices.map(v=>v.join(',')).sort());
assert.ok(signed.every(c=>c.nonbalanced.length===0&&c.vertices.length===17));
console.log(JSON.stringify({node:process.version,upper:verdict,equality:totals,signed_facets:signed.map(c=>c.size)}));

const fold=boundaryChecks(),physicalNeighborhood=P.sites.map(i=>P.sites.reduce((m,j,k)=>m|((A[i]>>j&1)<<k),0)),proved=fold.supportCensus(physicalNeighborhood);
assert.deepEqual(caseFile.summary.filter(c=>c.boundary).map(c=>c.chart),[6,11]);
const full=[6,11].map(i=>fold.checkContact(charts[i],proved.known,physicalNeighborhood));
console.log(JSON.stringify({original:111,full_equality:full}));
