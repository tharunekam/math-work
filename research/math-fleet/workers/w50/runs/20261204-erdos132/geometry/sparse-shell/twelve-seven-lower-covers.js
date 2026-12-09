'use strict';
const {diameterGraphs,makeGrade}=require('./thirteen-secondary-diameters.js');
const {absoluteQuartets}=require('../../certificates/seventeen-diameter-graphs/verify_lower_endpoints.js');
function replay(m,limit=260,quartet=true){const C={9:7,10:9,11:11,12:13}[m];const grade=makeGrade(m,quartet?absoluteQuartets([C])[0].bits:null,limit);
const out=[];for(const g of diameterGraphs(m,5))if(g.cover===5)out.push({...g,...grade(g)});return out;}
module.exports={replay};
if(require.main===module)for(const r of replay(Number(process.argv[2]),Number(process.argv[3]||260),!process.argv.includes('--no-quartet')))console.log(JSON.stringify(r));
