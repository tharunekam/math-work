'use strict';
const {lattice,registry}=require('./physical.cjs');
function descendants(words){
 const K=lattice(15),reg=registry(K),V=Array.from({length:15},(_,i)=>i),flags=[],counts={parents:words.length,absentRootEdges:0,uniqueOld:0,degreePass:0};
 const ix=(a,b,c)=>K.index[(1<<a)|(1<<b)|(1<<c)];
 for(const[id,word]of words.entries()){const b=Uint8Array.from(word,Number),has=(a,d,c)=>b[ix(a,d,c)],deg=new Uint8Array(15),common=V.map(i=>i>1&&has(0,1,i));
 for(let x=0;x<b.length;x++)if(b[x])for(const u of K.points[x])deg[u]++;
 for(const r of[0,1])for(let i=2;i<15;i++)for(let j=i+1;j<15;j++)if(!has(r,i,j)){counts.absentRootEdges++;
   const witnesses=V.filter(k=>![r,i,j].includes(k)&&has(k,i,j)&&has(k,r,i)&&has(k,r,j));if(witnesses.length!==1||witnesses[0]<2)continue;counts.uniqueOld++;
   const k=witnesses[0],floor=common[k]?54:55;if(deg[k]<=floor)continue;counts.degreePass++;const v=b.slice();v[ix(r,i,j)]=1;v[ix(k,i,j)]=0;
   if(v.some((yes,t)=>yes&&K.other[t].some(a=>a.every(d=>v[d]))))throw Error('tetrahedron after exchange');
   const [,index]=reg.insert(v);flags.push([id,r,i,j,k,index]);}}
 return{counts,flags,words:reg.words.map(w=>w.join(''))};
}
module.exports={descendants};
