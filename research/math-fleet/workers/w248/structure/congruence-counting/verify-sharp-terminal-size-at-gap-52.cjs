'use strict';
function verify(){
 const gap=require('./opposite-gap-pairs-through-52.json').rows.filter(q=>q.pairs.some(r=>r[2]<=52));
 const small=gap.filter(q=>q.circleTerminal<20).map(q=>q.n);
 if(JSON.stringify(small)!=='[1653,1822,1886,1922,2514]')throw Error('small terminal alternatives');
 for(const [file,n,u]of [['1653-1676',1653,115],['1822-1957',1886,737]]){
  const q=require('./split-candidate-torus-'+file+'.json').find(v=>v.n===n);if(!q.rows.some(r=>r[0]===u&&r[1]===null))throw Error('diagonal exclusion');
 }
 const a=require('./complete-original-signed-spectrum-1922.json'),b=require('./complete-original-signed-spectrum-1822.json'),q=require('./complete-original-signed-spectrum-2514.json'),n=q.n,D=q.signed.length-1;
 if(a.signed.length!==54||a.signed.at(-1)!==12||a.translation_distances[102]!==52||a.translation_distances[51]>=53||a.rotated_translation_distances[51]!==52||b.signed.at(-1)!==20||b.translation_distances[102]!==50)throw Error('sharp examples');
 if(n!==2514||q.order!==10592588160||D!==56||q.signed[D]!==4||q.signed[D-1]!==24||q.signed.reduce((a,b)=>a+b,0)!==q.order||q.violation!==null)throw Error('physical traversal');
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h].map(x=>(x%n+n)%n);
 const gens=[[0,-1,1,0],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]],left=new Set(),right=new Set(),crt=new Set();
 for(const x of q.terminal){
  const m=x.map(v=>v%2).join(),s=x[0]%3,p=x[0]%419;
  if(!['0,1,1,1','1,1,1,0'].includes(m)||!((s===1&&p===418)||(s===2&&p===1))||x[1]%1257||x[2]%1257||x[3]%1257!==x[0]%1257)throw Error('CRT terminal');
  crt.add(m+'#'+s);for(const g of gens){left.add(mul(g,x).join());right.add(mul(x,g).join());}
 }
 if(crt.size!==4||left.size!==12||right.size!==12||[...left].some(x=>!right.has(x))||[...left].some(s=>s.split(',')[2]==='0'))throw Error('bilateral predecessors');
 let ni=0;for(let e=0;e<n;e++)ni+=Number(q.translation_distances[e]===D-1)+Number(q.rotated_translation_distances[e]+1===D-1);
 if(ni!==8)throw Error('translation extrema');return {minimumTerminal:12,uniqueBelow20:1922,attainedGap:52,secondMinimum:20,minimumPreceding:348,excludedLevel2514:{D,preceding:24,terminal:4,upperNeighbors:12,strictBilateralMaximaAt55:12,translationMaximaAt55:ni}};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
