import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const p=read('price-forest.json'),a=physicalAdj(),B=blocks(p,a),v=verifySeedForest(p,a),points=read('integer-representatives.json');
if(p.target!==24543||p.sites.length!==13||v.automorphisms!==1||points.length!==v.residuals.length)throw Error('domain mismatch');
let lo=Infinity,hi=0;
for(const [k,z] of points.entries()){const {I,U,w}=z;if(I!==v.residuals[k].I||U!==v.residuals[k].U||w.length!==13||!w.every(x=>Number.isSafeInteger(x)&&x>0))throw Error('wrong strict capacity');
const rows=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,r])=>m&U?r:r.map(x=>-x)),B.fail(I,U));if(rows.some(r=>r.reduce((s,t,j)=>s+BigInt(t)*BigInt(w[j]),0n)<=0n))throw Error('outside strict physical cone');const s=w.reduce((x,y)=>x+y);lo=Math.min(lo,s);hi=Math.max(hi,s);}
if(lo!==26||hi!==284||points.length!==238)throw Error('integer receipt');console.log(JSON.stringify({owners:p.forest.length,strictPoints:points.length,minimum:lo,maximum:hi,...v.stats}));
