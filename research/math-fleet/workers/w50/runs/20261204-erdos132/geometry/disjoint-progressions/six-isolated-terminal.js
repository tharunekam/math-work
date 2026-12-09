'use strict';
const {field}=require('./six-number-field.js'),{grade}=require('./six-physical-residue.js'),{grade:real}=require('./four-color-bank-cliques.js');
function run(rows){
 const unique=[...new Map(rows.map(r=>[r.id+'/'+r.p.join(),r])).values()],out=[];
 for(const s of unique){const test=grade(s);if(!test.survive){out.push(test);continue;}
  if(s.p.join()!=='-1,3')throw Error('nonrational residual');const F=field(s.p),q=s.q.map(v=>{const a=F.affine(v);return Number(a[0])/Number(a[2]);});
  const [t,c,X,Y,H]=q,x=6*X,y=4*(Y-c*X),P=[[-6,0],[0,0],[6,0],[x-6*c,y-3],[x,y],[x+6*c,y+3]];
  if(!P.flat().every(Number.isInteger)||t!==1||H!==1/3||Math.abs(c)!==1/2||x*x+3*y*y!==12)
   throw Error('unexpected real frame');
  const r=real(0,0,11,{P,S:3},2);if(r.survive)throw Error('physical survivor');out.push({...test,real:{P,S:3,...r}});
 }
 return out;
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(require('./six-isolated-lines.json'))));
