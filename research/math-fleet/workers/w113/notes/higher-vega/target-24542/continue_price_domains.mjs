import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {weightPoly,rayHalves,midpoint} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {certificateSearch} from '../minimal-capacity-triangles/refine_sharp_capacity_cells.mjs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {quickPriceCone} from './quick_price_cone.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';
import {solveDiagonalPriceCone} from '../target-22526/diagonal-price-game.mjs';
import {scaledPriceCone} from '../target-22526/scaled-price-game.mjs';

function tinyCertificate(adj,sites,vertices) {
  const n=sites.length,cache=new Map();
  const search=certificateSearch(adj,sites,{options:38,iterations:130,maxDepth:10,maxNodes:70});
  const proof=search(vertices);
  if(!proof)return null;
  function encode(V,t){
    if(t.split){const [i,j]=t.split,mid=midpoint(V[i],V[j]),left=V.slice(),right=V.slice();left[i]=mid;right[j]=mid;
      return {bisect:t.split,left:encode(left,t.left),right:encode(right,t.right)};}
    const opts=V.map(v=>{const k=v.join(',');if(!cache.has(k))cache.set(k,rayHalves(adj,{sites,vertices:[v]})[0].all);return cache.get(k);});
    const terms=(t.psd||t).map(([weight,...is])=>({kind:'physical',weight:String(weight),endpoint:is.map((id,i)=>{
      const y=opts[i][id].y;let mask=0,pivot=n;for(let k=0;k<n;k++)if(y[k]>0){if(y[k]===2*V[i][k])mask|=1<<k;else{if(pivot!==n)throw Error('second partial site');pivot=k;}}
      return (n+1)*mask+pivot;})}));
    return {n:V.length,terms,...(t.psd?{method:'psd-minorant'}:{})};
  }
  return encode(vertices,proof);
}

export function continueTarget(poly,seed,adj,index,previous=null,{budget=25,avoidSharpApex=false}={}) {
  const n=poly.sites.length,space=2**n,code=seed.orbits[index],I=Math.floor(code/space),U=code%space,B=blocks(poly,adj);
  if(previous&&(previous.I!==I||previous.U!==U||previous.index!==index))throw Error('wrong checkpoint');
  const ext=B.owner(I).concat(B.choices(I,1,10).map(([m,r])=>m&U?r:r.map(x=>-x)),B.fail(I,U)),rows=B.base.concat(ext);
  const V=clipPoly(poly,B.base,ext,5000).vertices;if(!V)throw Error('exact ray budget');
  const sharp=avoidSharpApex?V.map(v=>{
    const support=v.map((x,j)=>x?j:-1).filter(j=>j>=0);
    return support.length===5&&support.every(j=>v[j]===v[support[0]]&&support.filter(k=>B.nb[j]>>k&1).length===2);
  }):null;
  let attempted=0;
  function fit(W,P){
    const target={sites:poly.sites,vertices:W};
    if(W.length<1050){const r=quickPriceCone(adj,target,{extended:W.length<=350});if(r)return r;}
    if(W.length<=25){const t=tinyCertificate(adj,poly.sites,W);if(t)return t;}
    if(n===12&&W.length<=140){const r=solveDiagonalPriceCone(adj,target,{palette:'independent',iterations:100});if(r.terms)return r;}
    if(n===12&&W.length<=80){const r=scaledPriceCone(adj,target,{iters:90,cap:45,restarts:5});if(r.terms)return r;}
    return null;
  }
  function processFace(F,P,old){
    if(old?.terms||old?.bisect)return old;
    let fs=null;
    if(Number.isInteger(old?.pull)){
      fs=faceFacets(V,rows,F).filter(([r,f])=>!f.includes(old.pull));const byRow=new Map(old.children.map(c=>[c.row,c.tree]));
      if(byRow.size!==fs.length||fs.some(([r])=>!byRow.has(r)))throw Error('wrong saved facets');
      return {pull:old.pull,children:fs.map(([r,f])=>({row:r,tree:processFace(f,P.concat(old.pull),byRow.get(r))}))};
    }
    const ids=P.concat(F),W=ids.map(i=>V[i]);const pending=()=>({pending:true,n:W.length});
    if(attempted>=budget)return pending();attempted++;
    if(P.length||W.length<=380){const cert=fit(W,P);if(cert)return cert;}
    if(F.length<=n-P.length)return pending();
    fs=faceFacets(V,rows,F).map(([r,f])=>({r,f,set:new Set(f)}));
    let best=null;
    for(const i of F){const opposite=fs.filter(a=>!a.set.has(i));if(!opposite.length)continue;
      const size=opposite.map(t=>t.f.length+P.length+1),m=Math.max(...size);
      const cost=size.reduce((s,n)=>s+(n/W.length)**2.15,0)+.4*m/W.length+.018*size.length;
      const penalty=sharp&&sharp[i]&&ids.some(j=>j!==i&&sharp[j])?4:0;
      if(!best||cost+penalty<best.cost)best={i,opposite,cost:cost+penalty};}
    if(!best)return pending();
    return {pull:best.i,children:best.opposite.sort((a,b)=>a.f.length-b.f.length||a.r-b.r).map(({r,f})=>({row:r,tree:processFace(f,P.concat(best.i),null)}))};
  }
  const result=processFace(V.map((_,k)=>k),[],previous);
  return {index,I,U,...result};
}

export function checkpointCounts(t){
 if(t.terms||t.bisect)return {positive:1,pending:0};
 if(t.pending)return {positive:0,pending:1};
 return t.children.reduce((s,c)=>{const x=checkpointCounts(c.tree);return {positive:s.positive+x.positive,pending:s.pending+x.pending};},{positive:0,pending:0});
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const [index,file,budget]=process.argv.slice(2),seed=JSON.parse(readFileSync(new URL('../capacity-price-cones/24542-price-forest.json',import.meta.url))),adj=physicalAdj();
 let old=null;try{old=JSON.parse(readFileSync(file,'utf8'));}catch(e){if(e.code!=='ENOENT')throw e;}
 const result=continueTarget(weightPoly(adj,24542),seed,adj,Number(index),old,{budget:Number(budget||25)});writeFileSync(file,JSON.stringify(result)+'\n');console.log(JSON.stringify(checkpointCounts(result)));
}
