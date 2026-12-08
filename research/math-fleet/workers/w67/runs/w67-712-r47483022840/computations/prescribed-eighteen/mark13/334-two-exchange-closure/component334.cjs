'use strict';
const {lattice,registry}=require('./physical.cjs');
function markedComponents16(seeds,limit=20000){
 const K=lattice(16),R=registry(K),parents=[],counts={initial:seeds.length,processed:0,missing:0,unique:0,exchanges:0},raw=seeds.map(s=>Uint8Array.from(s,Number));for(const w of raw)R.insert(w);
 let stopped=false;for(let i=0;i<R.words.length;i++){if(i===limit){stopped=true;break;}const w=R.words[i],children=new Set;counts.processed++;
  for(let p=0;p<w.length;p++)if(!w[p]){counts.missing++;let t=null,more=false;for(const row of K.other[p])if(row.every(j=>w[j])){if(t){more=true;break;}t=row;}
   if(!t)throw Error('unblocked E334/c11 nonedge');if(more)continue;counts.unique++;
   for(const j of t)if(((K.triples[p]&3)===3)===((K.triples[j]&3)===3)){counts.exchanges++;const v=w.slice();v[p]=1;v[j]=0;children.add(R.insert(v)[1]);}
  }parents.push([...children].sort((a,b)=>a-b));
 }return{counts,stopped,adj:parents,words:R.words.map(w=>w.join(''))};
}
module.exports={markedComponents16};
