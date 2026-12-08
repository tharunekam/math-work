import {searchCapacities} from './nine-hue-bitset.mjs';
export function tenHueCharts(size){
 const H=[1,2,3,4,5,6],seen=new Set(),rows=[],hits=[];
 function visit(B){if(B.length===7){if(B.reduce((a,b)=>a+b)!==10||B.filter(x=>x===1).length>3)return;const key=H.map(g=>[0,...H.map(h=>B[h*g%7])].join()).sort()[0];if(seen.has(key))return;seen.add(key);const b=key.split(',').map(Number),single=b.filter(x=>x===1).length;
 for(const mode of single===3?['tangent']:['ring','tangent']){const r=searchCapacities(mode,[0,7**(single-1)],size,b);rows.push({b,...r.stats});hits.push(...r.examples.map(x=>({b,mode,palette:x.palette})));}return;}
 for(let k=1;k<=3;k++)visit([...B,k]);}
 visit([0]);rows.sort((a,b)=>a.b.join().localeCompare(b.b.join())||a.mode.localeCompare(b.mode));if(seen.size!==13||rows.reduce((s,x)=>s+x.palettes,0)!==6025395)throw Error('incomplete palette coverage');return {rows,hits};
}
