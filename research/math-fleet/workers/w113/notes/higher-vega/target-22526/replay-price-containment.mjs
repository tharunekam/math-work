import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {physicalAdj,blocks,autos} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly,verifyPortfolio} from './replay-positive-cones.mjs';
import {auditPull,faceFacets} from './replay-price-faces.mjs';
const read=f=>readFileSync(new URL(f,import.meta.url)),json=f=>JSON.parse(read(f));
function rank(rows){
 const q=1000003,a=rows.map(v=>v.map(x=>(x%q+q)%q));let h=0;
 for(let j=0;j<12;j++){let i=h;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;
  [a[i],a[h]]=[a[h],a[i]];let x=a[h][j],iv=1;
  for(let p=q-2;p;p>>=1){if(p&1)iv=iv*x%q;x=x*x%q;}
  for(let k=h+1;k<a.length;k++){const t=a[k][j]*iv%q;for(let l=j;l<12;l++)a[k][l]=(a[k][l]-t*a[h][l]%q+q)%q;}h++;
 }return h;
}
export function replayContainment(record){
 const b=read(record.base);if(createHash('sha256').update(b).digest('hex')!==record.base_sha256)throw Error('wrong original spine');
 const source=JSON.parse(b),s=json('physical-regions.json'),p={sites:s.sites,vertices:s.rays},forest=json('maximum-independent-price-forest.json');
 const adj=physicalAdj(),B=blocks(p,adj),root=source.cores.find(n=>n.I===record.I&&n.U===record.U);
 if(!root)throw Error('unregistered price cone');
 const {I,U}=record,extra=B.owner(I).concat(B.choices(I,1,10).map(([m,r])=>m&U?r:r.map(x=>-x)),B.fail(I,U)),rows=B.base.concat(extra),V=clipPoly(p,B.base,extra,4000).vertices;
 const perm=record.coordinate_permutation;
 if(!autos(p,adj).some(g=>g.length===perm.length&&g.every((v,k)=>v===perm[k])))throw Error('not a physical automorphism');
 function at(path){
  let n=root,F=V.map((_,i)=>i),P=[];
  for(const x of path){if(!n.children||!F.includes(n.pull))throw Error('nonphysical pull path');
   const f=faceFacets(V,rows,F).find(([j,t])=>j===x&&!t.includes(n.pull)),sub=n.children.find(([j])=>j===x);
   if(!f||!sub)throw Error('wrong facet');F=f[1];P.push(n.pull);n=sub[1];}
  const W=P.concat(F).map(i=>V[i]);if(rank(W)!==12)throw Error('lower-dimensional subclaim');
  return {W,n};
 }
 function complete(n){if(n.terms)return true;if(n.children)return n.children.every(x=>complete(x[1]));if(n.priceCut)return complete(n.positive)&&complete(n.negative);if(n.bisect)return complete(n.left)&&complete(n.right);return false;}
 const target=at(record.target),donor=at(record.donor);
 if(!target.n.pending||!complete(donor.n))throw Error('target must be open and donor already fully certified');
 const map=new Map(donor.W.map((v,i)=>[v.join(','),i]));
 const ids=target.W.map(v=>map.get(perm.map(i=>v[i]).join(',')));
 if(ids.some(i=>i===undefined)||ids.length!==record.target_to_donor.length||ids.some((v,i)=>v!==record.target_to_donor[i])||new Set(ids).size!==ids.length)throw Error('wrong or missing transformed generator');
 function only(n,k,F,P){if(k===record.donor.length)return n;const fs=faceFacets(V,rows,F),Q=P.concat(n.pull);return {pull:n.pull,children:n.children.map(([j,child])=>{const T=fs.find(([r])=>r===j)[1];return [j,j===record.donor[k]?only(child,k+1,T,Q):{pending:'outside donor',n:T.length+Q.length}];})};}
 const packet={mask:22526,allow_pending:true,cores:[{I,U,...only(root,0,V.map((_,i)=>i),[])}]};
 const donorReplay=auditPull(packet,p,forest,adj,B,autos,blocks,clipPoly,verifyPortfolio,faceFacets,rank);
 const prefix='/'+record.donor.join('/');
 if(donorReplay.pending.some(x=>x[2]===prefix||x[2].startsWith(prefix+'/'))||donorReplay.certified_pyramids===0)throw Error('pending donor');
 return {I,U,target:record.target,donor:record.donor,full_target_covered:true,physical_dimension:12,distinct_target_rays:ids.length,donor_rays:donor.W.length,donor_leaves:donorReplay.certified_pyramids,donor_selectors:donorReplay.selectors,donor_coefficients:donorReplay.polarizations};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const m=json(process.argv[2]||'central-containment-34.json'),r=replayContainment(m);
 if(m.expected&&JSON.stringify(m.expected)!==JSON.stringify(r))throw Error('different registered receipt');
 console.log(JSON.stringify(r,null,2));
}
