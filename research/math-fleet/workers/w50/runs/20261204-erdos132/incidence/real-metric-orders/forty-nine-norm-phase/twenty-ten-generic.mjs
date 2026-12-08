import {readFileSync} from 'node:fs';
import {tenHueCharts} from './ten-hue-capacity-charts.mjs';
const {rows,hits}=tenHueCharts(20),reference=JSON.parse(readFileSync(new URL('./twenty-padded-cosets.json',import.meta.url)));
const obs=hits.map(x=>[x.mode,x.b.join(),x.palette.join()].join(':')).sort(),want=reference.map(x=>['tangent',x.b.join(),x.P.join()].join(':')).sort();
if(obs.length!==11||obs.join('|')!==want.join('|'))throw Error('unknown 20-site palette');console.log(JSON.stringify(rows,null,2));
