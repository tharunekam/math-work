import {readFileSync,writeFileSync} from 'node:fs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {priceByEdgeSubdivision} from './price-edge-subdivision.mjs';
import {sharpData} from './audit-sharp-prices.mjs';
const [input,out,depth='1']=process.argv.slice(2);
const f=JSON.parse(readFileSync(input)), F=JSON.parse(readFileSync(new URL('price-forest.json',import.meta.url)));
const vertices=f.vertices||f.targetOrder.map(k=>f.old.concat([f.added])[k]), nb=f.neighborMasks||f.nb, I=F.orbits[f.index]>>13;
const menus=JSON.parse(readFileSync(new URL('sharp-root-menus.json',import.meta.url))).roots[f.index];
const sharpPolicies=Object.fromEntries(menus.pentagons.map((m,i)=>[m,menus.labels[i].map(k=>sharpData(m,nb).options[k])]));
const db=JSON.parse(readFileSync(new URL('certified-greedy-bank.json',import.meta.url)));
const seedPolicies=[...new Map([...(db.owners[I]||[]),...db.all].map(x=>[x.slice(0,3).join(),x.slice(0,3)])).values()];
const events=[],tree=priceByEdgeSubdivision(physicalAdj(),{sites:F.sites,vertices},{extended:true,sharpPolicies,seedPolicies,maxDepth:Number(depth),onSplit:e=>events.push(e)});
function count(t){ return t.terms?1:count(t.left)+count(t.right); }
const solved=tree?count(tree):0, pending=tree?0:1;
writeFileSync(out,JSON.stringify({index:f.index,path:f.path,solved,pending,events,tree:tree||{pending:true,n:vertices.length}})+'\n');
console.log(JSON.stringify({solved,pending,events}));
