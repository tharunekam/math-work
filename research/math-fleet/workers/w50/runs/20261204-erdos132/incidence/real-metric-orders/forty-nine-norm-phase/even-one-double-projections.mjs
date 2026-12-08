import {weightedWaves} from './weighted-integer-probes.mjs';
const H=[1,2,3,4,5,6],out=[];
for(const n of [20,22,24,26,28,30,32,34,36,38]){
 const m=n/2-1,seen=new Set(),rows=[];
 function visit(B){if(B.length===7){if(B.reduce((a,b)=>a+b)!==m||B.filter(x=>x===1).length>3)return;
 const key=H.map(g=>[0,...H.map(h=>B[h*g%7])].join()).sort()[0];if(seen.has(key))return;seen.add(key);
 const b=key.split(',').map(Number),w=weightedWaves(n,n+2,b,b.map(x=>(n+1)*x));rows.push({b,w});return;}for(let k=1;k<=3;k++)visit([...B,k]);}
 visit([0]);out.push({n,regimes:rows.length,undecided:rows.filter(t=>!t.w).map(t=>t.b),maximumCoefficient:Math.max(...rows.map(t=>Math.max(...(t.w?.w??[0]).map(Math.abs))))});}
if(out.flatMap(x=>x.undecided.map(b=>[x.n,b.join()])).join()!=='26,0,2,2,2,2,2,2,38,0,3,3,3,3,3,3')throw Error('unexpected balanced regime');console.log(JSON.stringify(out,null,2));
