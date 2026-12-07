import {readFileSync,writeFileSync,renameSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks,autos} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly,verifyPortfolio} from './replay-positive-cones.mjs';
import {faceFacets,auditPull} from './replay-price-faces.mjs';
import {refineActualDomain,frontierSummary} from './resume-actual-cone.mjs';

const json = name => JSON.parse(readFileSync(new URL(name,import.meta.url)));
const rank = function (A){const q=1000003;const inv=x=>{let y=1,n=q-2;for(;n;n>>=1,x=x*x%q)if(n&1)y=y*x%q;return y};const a=A.map(z=>z.slice());let h=0;for(let i=0;i<12;i++){let j=h;for(;j<a.length&&!a[j][i];j++);if(j===a.length)continue;[a[h],a[j]]=[a[j],a[h]];const b=inv(a[h][i]);for(let j=h+1;j<a.length;j++){const f=a[j][i]*b%q;for(let k=i;k<12;k++)a[j][k]=(a[j][k]-f*a[h][k])%q;if(a[j][i])throw Error('elimination');}h++;}return h;};
export function originalRegion(U, route) {
  if(![2,34].includes(U)||!route.length)throw Error('expected a canonical pending central price region');
  const src=json('physical-regions.json'), forest=json('maximum-independent-price-forest.json'),
    p={sites:src.sites,vertices:src.rays}, adj=physicalAdj(),B=blocks(p,adj),I=668;
  const ext=B.owner(I).concat(B.choices(I,1,10).map(([mask,r])=>mask&U?r:r.map(x=>-x)),B.fail(I,U));
  const rows=B.base.concat(ext),V=clipPoly(p,B.base,ext,4000).vertices;
  const n=json(U===2?'price-faces-frontier.json':'price-faces-remaining-668-34.json').cores.find(r=>r.I===I&&r.U===U);
  let P=[],F=V.map((_,i)=>i),node=n;
  for(const label of route) {
    const f=faceFacets(V,rows,F).find(([j])=>j===label);
    if(!f||f[1].includes(node.pull))throw Error('not an opposite facet');
    P.push(node.pull);F=f[1];node=node.children.find(([j])=>j===label)?.[1];
    if(!node)throw Error('unknown original geometric path');
  }
  if(!node.pending)throw Error('this pristine original path is already closed');
  return {p,adj,B,forest,I,U,rows,V,n,node,F,P};
}
export function replayBeforeSaving(context,tree) {
  const {p,adj,B,forest,n,node}=context;
  for(const k of Object.keys(node))delete node[k];
  Object.assign(node,tree);
  return auditPull({mask:22526,cores:[n],allow_pending:true},p,forest,adj,B,autos,blocks,clipPoly,verifyPortfolio,faceFacets,rank);
}
// Arguments: flag, original path (e.g. 53/56), input packet or -, output packet, options JSON.
// Each packet contains the original path, its actual proof tree, and a replay of the entire starting root.
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [flag,routeSpec,prior,out,options='{}']=process.argv.slice(2);
  const U=Number(flag),route=routeSpec.split('/').map(Number);
  const context=originalRegion(U,route);
  const past=prior==='-'?null:JSON.parse(readFileSync(prior));
  if(past&&(past.mask!==22526||past.I!==668||past.U!==U||past.path.join('/')!==routeSpec))throw Error('prior packet covers another region');
  const answer=refineActualDomain(context,past?.tree,JSON.parse(options));
  const verification=replayBeforeSaving(context,answer.tree);
  const packet={mask:22526,I:668,U,path:route,tree:answer.tree,summary:frontierSummary(answer.tree),original_root_replay:verification};
  writeFileSync(out+'.tmp',JSON.stringify(packet)+'\n');renameSync(out+'.tmp',out);
  console.log(JSON.stringify({attempts:answer.attempts,summary:packet.summary,original_full_root:verification}));
}
