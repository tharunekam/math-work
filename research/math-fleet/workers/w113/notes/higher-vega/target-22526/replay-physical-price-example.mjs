import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {physicalAdj,blocks,autos} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly,verifyPortfolio} from './replay-positive-cones.mjs';
import {faceFacets} from './replay-price-faces.mjs';
import {pyramidRows} from './linear-price-hulls.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url)),json=n=>JSON.parse(read(n));
const ex=json('price-plane-example.json');if(ex.source!=='price-faces-frontier.json')throw Error('unexpected original root');
const orig=read(ex.source);if(createHash('sha256').update(orig).digest('hex')!==ex.source_sha256)throw Error('original source digest');
const s=json('physical-regions.json'),p={sites:s.sites,vertices:s.rays},forest=json('maximum-independent-price-forest.json'),adj=physicalAdj(),B=blocks(p,adj),I=ex.owner,U=ex.eligible;
if(!forest.orbits.includes(4096*I+U)||JSON.stringify(p.sites)!==JSON.stringify(ex.physical_sites))throw Error('incorrect original region');
const extra=B.owner(I).concat(B.choices(I,1,10).map(([m,r])=>U&m?r:r.map(x=>-x)),B.fail(I,U)),V=clipPoly(p,B.base,extra,3800).vertices,rows=B.base.concat(extra),P=[];let F=V.map((_,i)=>i),tree=JSON.parse(orig).cores.find(z=>z.I===I&&z.U===U);
for(const name of ex.facets){const ff=faceFacets(V,rows,F).filter(([j,k])=>!k.includes(tree.pull));if(ff.length!==tree.children.length||ff.some(([j],i)=>j!==tree.children[i][0]))throw Error('incomplete source face partition');const q=ff.find(([j])=>j===name);if(!q)throw Error('no such original facet');P.push(tree.pull);tree=tree.children.find(([j])=>j===name)[1];F=q[1];}
const W=P.concat(F).map(i=>V[i]),H=pyramidRows(V,F,P,rows,faceFacets),proof=ex.proof,q=proof.priceCut;
if(W.length!==ex.source_vertices||H.length!==ex.complete_facet_inequalities||q.length!==12||q.some(x=>!Number.isSafeInteger(x)))throw Error('wrong exact hull');const out=[];
for(const [side,cut,t] of [['positive',q,proof.positive],['negative',q.map(x=>-x),proof.negative]]){const Y=clipPoly({sites:p.sites,vertices:W},H,[cut],1200).vertices;if(!Y||!t.terms)throw Error('missing verified side');const r=verifyPortfolio({mask:22526,cores:[{I,U,...t}]},{sites:p.sites,rays:p.vertices},forest,autos,blocks,()=>({vertices:Y}));out.push({side,vertices:Y.length,selectors:r.portfolio_terms,negative_pairs:r.negative_mixed_pairs||0,polarizations:r.extreme_ray_pair_inequalities});}
if(JSON.stringify(out)!==JSON.stringify(json('price-plane-example-replay.json')))throw Error('receipt mismatch');console.log(JSON.stringify(out,null,2));
