import {weightedWaves} from './weighted-integer-probes.mjs';
// For a mass function of total 22 on 21 occupied digits with one double,
// its diagonal sum of squared masses is 24. If all ten new hues are abundant,
// the norm banks have exactly E_h=23 b_h. Expand eight projected squares as
// in ODD-MAXIMAL-DIGIT-HISTOGRAMS.md, replacing n by 24 only in the diagonal.
const seen=new Set(),H=[1,2,3,4,5,6],out=[];
function visit(B){if(B.length===7){if(B.reduce((a,b)=>a+b)!==10||B.filter(x=>x===1).length>3)return;const key=H.map(g=>[0,...H.map(h=>B[h*g%7])].join()).sort()[0];if(seen.has(key))return;seen.add(key);const b=key.split(',').map(Number),proof=weightedWaves(22,24,b,b.map(x=>23*x));if(!proof)throw Error('undecided weighted budget');out.push({b,proof});return;}for(let k=1;k<=3;k++)visit([...B,k]);}
visit([0]);if(out.length!==13)throw Error('weighted budget enumeration');console.log(JSON.stringify(out,null,2));
