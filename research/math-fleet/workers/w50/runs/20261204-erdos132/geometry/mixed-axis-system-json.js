'use strict';
const {mixedAxisObservers}=require('./five-circular-eight-three-mixed-axis.js');
function frame(bank,id) {
 const z=bank.build(bank.records[id].word),K=bank.K,guard=[z.off,z.central,...z.forbidden,...K.D];
 for(let i=0;i<K.D.length;i++)for(let j=0;j<i;j++)guard.push(K.sub(K.D[i],K.D[j]));
 const terms=p=>[...p].map(([k,v])=>[...K.unpack(k),String(v)]);
 return {id,word:bank.records[id].word,seed:terms(z.r),guards:guard.map(terms),groups:z.options.map(g=>g.map(terms))};
}
module.exports={frame};
if(require.main===module){const b=mixedAxisObservers(),i=Number(process.argv[2]);console.log(JSON.stringify(frame(b,i)));}
