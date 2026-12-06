const fs=require('fs'),n=+process.argv[2],start=+process.argv[3],stop=+process.argv[4];
const rows=require('./inputs-58-60.json').records.filter(v=>v.order===n),r=rows[0];const ceil=(x,u)=>Math.ceil(Number(x)/u);
let s=fs.readFileSync('small-58-60.js','utf8').replaceAll('N=55','N='+n).replaceAll('rows.length!==3','rows.length!==1').replaceAll('row.order!==i+55','row.order!==i+'+n).replaceAll('q(704,100000)','q('+ceil(r.RoperatorUpper,1e6)+',100000)').replaceAll('q(640,1000)','q('+ceil(-Number(r.minimumLagSum),1e8)+',1000)').replaceAll('q(216,1000)','q('+ceil(2*Number(r.maximumGradientLength),1e8)+',1000)').replaceAll('q(475,1000)','q('+ceil(r.maximumLagOperator,1e8)+',1000)');
fs.writeFileSync('small-probe-'+n+'.js',s);
