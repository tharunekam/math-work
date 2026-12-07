import {readFileSync} from 'node:fs';
import {physicalAdj,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8')),p=read('price-forest.json'),A=physicalAdj(),P=weightPoly(A,24543),points=verifySeedForest(p,A).residuals;
const data=read('certified-price-cores.json');for(const r of data){if(!points[r.index]||r.I!==points[r.index].I||r.U!==points[r.index].U)throw Error('invalid forest index');}
const owners=[2688];
for(const I of owners){
 const exact=points.flatMap((p,i)=>p.I===I?[i]:[]);
 const certified=data.filter(r=>r.I===I).map(r=>r.index);
 if(!exact.length||exact.join(',')!==certified.join(','))throw Error('uncovered owner');
}
const receipt=verifyHardPricePacket({mask:24543,cores:data},P,p,A);if(JSON.stringify(receipt)!==JSON.stringify(read('certified-price-replay.json')))throw Error('receipt mismatch');console.log(JSON.stringify(receipt));
