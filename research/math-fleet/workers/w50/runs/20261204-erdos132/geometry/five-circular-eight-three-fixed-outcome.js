'use strict';
function summarize(supports,batches,exactBatches){
 const S=supports.supports, all=batches.flat(), X=new Map(exactBatches.flat().map(r=>[r.index,r])), same=(A,B)=>JSON.stringify(A)===JSON.stringify(B), sorted=a=>[...new Set(a)].sort((x,y)=>x-y),check=(t,m)=>{if(!t)throw Error(m);};
 check(all.length===S.length,'trace support coverage');
 const result={words:supports.rawRecords,rawProjectionPolynomials:supports.rawProjectionPolynomials,coprimeParts:supports.coprimeParts,realTraceFactors:S.length,realRoots:0,wordRootBindings:0,bernsteinCells:0,bernsteinExclusions:0,bernsteinPhysicalCells:0,exactSupports:0,exactWordRootBindings:0,exactPhasePieces:0,exactPhaseAtoms:0,exactCells:0,maximumExtras:0};
 for(const [i,host] of S.entries()){const r=all[i];check(r.index===i&&same(r.trace,host.poly),'trace identity '+i);
 const key=(k,id)=>k+','+id,required=new Set(host.realRoots.flatMap((_,k)=>host.recordIds.map(id=>key(k,id))));result.realRoots+=host.realRoots.length;
 const tails=[];for(const z of r.results){check(required.delete(key(z.root,z.id)),'word/root coverage '+i);result.wordRootBindings++;
 result.bernsteinCells+=z.visited||0;result.bernsteinExclusions+=z.excluded||0;result.bernsteinPhysicalCells+=z.physical||0;result.maximumExtras=Math.max(result.maximumExtras,z.upper||0);if(z.zeroNorm||z.overflow||z.tails.length)tails.push(z);}
 check(!required.size,'missing root '+i);if(!tails.length){check(!X.has(i),'redundant exact support '+i);continue;}
 const ex=X.get(i);check(ex&&!ex.wild&&same(sorted(ex.ids),sorted(tails.map(z=>z.id)))&&same(sorted(ex.roots),sorted(tails.map(z=>z.root))),'exact root/id bindings '+i);X.delete(i);result.exactSupports++;result.exactWordRootBindings+=tails.length;
 check(ex.factors.every(f=>!f.wild.length),'wild phase '+i);result.exactPhasePieces+=ex.factors.length;result.exactPhaseAtoms+=ex.factors.reduce((n,f)=>n+f.atoms.length,0);
 const active=ex.factors.some(f=>f.atoms.length);check(ex.real.length===Number(active),'missing physical grade '+i);for(const t of ex.real){check(t.i===0&&t.unresolved.length===0,'physical tail '+i);result.exactCells+=t.visited;result.maximumExtras=Math.max(result.maximumExtras,t.upper);}}
 check(X.size===0&&result.maximumExtras<12,'three-fixed terminal threshold');return result;
}
module.exports={summarize};
if(require.main===module){const fs=require('fs'),base=process.argv[2]||__dirname+'/five-circular-eight-three-fixed-spokes',load=s=>JSON.parse(fs.readFileSync(base+'/'+s,'utf8')),names=fs.readdirSync(base).sort(),list=prefix=>names.filter(s=>s.startsWith(prefix)&&s.endsWith('.json')).map(load);console.log(JSON.stringify(summarize(load('supports.json'),list('bernstein-'),list('exact-')),null,2));}
