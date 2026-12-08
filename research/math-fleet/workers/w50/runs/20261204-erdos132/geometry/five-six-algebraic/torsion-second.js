'use strict';
const {orders,split}=require('./torsion-first.js');
const {records,scan}=require('./residue-scan.js');
function reverse(m,factors,start,end){
 const B=records(m),swap=(([a,b])=>[b,a]),D={factors:factors.factors.map(r=>({...r,poly:r.poly.map(([a,b,c])=>[b,a,c])}))};for(const k of ['pins','axes','H'])B[k]=B[k].map(swap);
 const O=[2,3,...orders([200,144][m])],out=[];
 for(const order of O.slice(start,end)){const trials=[];for(const base of [16001,42001]){const {p,u}=split(order,base),r=scan(m,D,p,u,B);trials.push({p,...r});if(!r.possible)break;}out.push({order,trials});}return out;}
module.exports={reverse};
if(require.main===module){const [m,a,b,o]=process.argv.slice(2);require('fs').writeFileSync(o,JSON.stringify(reverse(+m,require('./factors-'+m+'.json'),+a,+b))+'\n');}
