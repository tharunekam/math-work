const fs=require('fs'), load=k=>fs.readFileSync(k,'utf8'), write=(k,s)=>fs.writeFileSync(k,s),json=k=>JSON.parse(load(k));
const input=json('inputs-58-60.json');write('gram-even-resolvent-51.js',load('gram-even-resolvent.js').replace('mul(34,prefix)','mul(35,prefix)'));
write('signed-odd-temple-51.js',load('signed-odd-temple-61.js').replace('q(178,1000)','q(178680,1000000)').replace('q(1785,10000)','q(178690,1000000)').replace('q(89260,1000000)','q(89410,1000000)').replace('q(426,1000)','q(430,1000)').replace('q(97,1000000)','q(149,1000000)'));
write('angular-spectrum-tail-51.js',load('angular-spectrum-tail-61.js').replaceAll('q(1402,1000)','q(1410,1000)'));
const p=require('./discrete-assignment-moments-90'),g=require('./global-assignment-moments'),cost=require('./raw-variance-assignment'),joint=require('./joint-capacity-second');const lo=+process.argv[2],hi=+process.argv[3],tag=lo+'-'+hi;
let T=[[20,973,1009],[24,969,1010],[28,965,1012],[32,960,1013],[35,957,1014],[40,952,1016],[45,948,1018],[50,944,1021],[55,938,1023],[60,933,1025],[70,925,1029]];
const prices=[],moments=[];for(const tier of T){prices.push(p.verify(lo,hi,...tier));moments.push(g.verify(lo,hi,...tier));}
write('price-'+tag+'.json',JSON.stringify({prices,moments}));console.log('completed-moments',tag);
const shells=[[1700,2100],[2000,2400],[2400,2900],[2900,3500],[3500,4200],[4200,4800],[4800,5400],[5400,6000]];
for(const [l,h] of shells){const rows=[],jointRows=[];for(let n=lo;n<=hi;n++){rows.push(cost.pricesForVariance(n,l,h));jointRows.push(joint.pricesForVariance(n,l,h));}write('variance-'+tag+'-'+l+'.json',JSON.stringify({rows,jointRows}));console.log('variance',tag,l);}
