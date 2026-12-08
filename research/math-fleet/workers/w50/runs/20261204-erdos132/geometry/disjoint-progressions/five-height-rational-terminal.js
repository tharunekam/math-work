'use strict';
const {grade}=require('./five-height-rational-grade.js');
const {grade:words}=require('./five-height-words.js');
const {run:heights}=require('./five-height-rationals.js');
const {possible,canonical}=require('./four-color-bank-cliques.js');
function terminal(){
 const rows=[];for(const h of [0,1]){const w=words(h,true),set=heights(h).rationals;
  for(const [a,b] of set){const z=grade(h,a,b,w);rows.push(z);if(!z.survive)continue;
   if(h!==0||a!==48||b!==1||z.survive!==1)throw Error('unexpected rational terminal');
   const full=grade(h,a,b,w,true),f=full.finalists[0];
   if(f.union.join('|')!==['12,0,0,1','28,0,0,1','36,0,0,1'].join('|'))throw Error('unexpected three fresh colours');
   if((12+28+36-8)%3===0)throw Error('need exact midline spoke');
   const palette=new Set([...full.oldCanon,...f.union.map(canonical)]);
   if(possible(f.points,full.S,palette,0,11,full.pins))throw Error('eleven bank sites');
  }
 }
 return rows;
}
module.exports={terminal};if(require.main===module)console.log(JSON.stringify(terminal()));
