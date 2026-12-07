import assert from 'node:assert/strict';
import {mkdirSync,readFileSync,renameSync,writeFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';
import {sharpData} from './audit-sharp-prices.mjs';
import {quickPriceCone} from './sharp-repaired-price.mjs';

const source=fileURLToPath(new URL('.',import.meta.url));
const [idArg,output,depthArg='2']=process.argv.slice(2);
const owner=Number(idArg),depth=Number(depthArg);
assert.ok(Number.isInteger(owner)&&owner>0&&output&&Number.isInteger(depth)&&depth>0);
const F=JSON.parse(readFileSync(join(source,'price-forest.json'),'utf8'));
const A=physicalAdj(),P=weightPoly(A,24543),B=blocks(P,A);
const R=verifySeedForest(F,A).residuals;
const storedMenus=JSON.parse(readFileSync(join(source,'sharp-root-menus.json'),'utf8'));
let activeMenu=null;
const wanted=R.flatMap(({I},k)=>I===owner?[k]:[]);
assert.ok(wanted.length);
mkdirSync(output,{recursive:true});
function save(name,x){const p=join(output,name),tmp=p+'.'+process.pid+'.tmp';writeFileSync(tmp,JSON.stringify(x)+'\n');renameSync(tmp,p);}
function getTree(index){for(const dir of [output,join(source,'checkpoints')]){const p=join(dir,'root-'+index+'.json');if(existsSync(p))return JSON.parse(readFileSync(p,'utf8'))}}
function hasPending(tree){if(!tree)return true;if(tree.pending)return true;if(tree.terms)return false;return Object.values(tree).some(v=>v&&typeof v==='object'&&hasPending(v));}
function scoreApex(vertex,facets,count,anchors,penalty){
  const opposite=facets.filter(([,face])=>!face.includes(vertex));
  if(!opposite.length)return Infinity;
  const ratios=opposite.map(([,face])=>(anchors+1+face.length)/count);
  return ratios.reduce((n,r)=>n+r**2.15,0)+0.4*Math.max(...ratios)+0.018*opposite.length+penalty;
}
function discover(V,rows,prev,depth){
  const balanced=V.map(v=>{const ss=v.flatMap((x,i)=>x?[i]:[]);return ss.length===5&&ss.every(i=>v[i]===v[ss[0]]&&ss.filter(j=>(B.nb[i]>>j)&1).length===2)});
  function go(face,anchors,old,remaining){
    if(old&&!hasPending(old))return old;
    const vertexIds=anchors.concat(face),n=vertexIds.length;
    if(old?.bisect)return old;
    if(anchors.length&&!old?.children){const q=quickPriceCone(A,{sites:P.sites,vertices:vertexIds.map(i=>V[i])},{extended:true,sharpPolicies:activeMenu});if(q)return q;}
    if(remaining===0)return old||{n,pending:true};
    const facets=faceFacets(V,rows,face);
    let apex=old?.pull;
    if(!Number.isInteger(apex)){
      let best=Infinity;
      const sharpCount=vertexIds.filter(i=>balanced[i]).length;
      for(const j of face){const score=scoreApex(j,facets,n,anchors.length,balanced[j]&&sharpCount>1?4:0);if(score<best){best=score;apex=j;}}
    }
    if(!Number.isInteger(apex))return old||{n,pending:true};
    const opp=facets.filter(([,f])=>!f.includes(apex)).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
    assert.ok(opp.length);
    const children=opp.map(([row,f])=>({row,tree:go(f,[...anchors,apex],old?.children?.find(x=>x.row===row)?.tree,remaining-1)}));
    return {pull:apex,children};
  }
  return go(V.map((_,j)=>j),[],prev,depth);
}
for(const index of wanted){
  const {I,U}=R[index];let t=getTree(index);
  const menu=storedMenus.roots[index];assert.deepEqual([menu.index,menu.I,menu.U],[index,I,U]);
  activeMenu=Object.fromEntries(menu.pentagons.map((mask,j)=>{
    const c=sharpData(mask,B.nb);
    return [mask,menu.labels[j].map(k=>c.options[k])];
  }));
  if(t)assert.deepEqual([t.index,t.I,t.U],[index,I,U]);
  if(hasPending(t)){
    const extra=B.owner(I).concat(B.choices(I,1,10).map(([v,s])=>v&U?s:s.map(x=>-x)),B.fail(I,U));
    const {vertices}=clipPoly(P,B.base,extra,16000);
    let direct=quickPriceCone(A,{sites:P.sites,vertices},{extended:true,sharpPolicies:activeMenu});
    t={index,I,U,...(direct||discover(vertices,B.base.concat(extra),t,depth))};
  }
  const unresolved=hasPending(t);
  const r=verifyHardPricePacket({mask:24543,cores:[t],allowPending:unresolved},P,F,A);
  assert.equal(!!r.pending,unresolved);
  save('root-'+index+'.json',t);save('receipt-'+index+'.json',r);
  console.log(JSON.stringify({index,I,U,...r}));
}
