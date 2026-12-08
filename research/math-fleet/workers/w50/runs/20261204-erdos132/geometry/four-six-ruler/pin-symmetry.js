'use strict';
const B=require('./observer-bank.js');
function group(src){
 const P=[];function perm(u,pool){if(!pool.length){P.push(u);return;}for(const j of pool)perm([...u,j],pool.filter(k=>k!==j));}perm([],[0,1,2,3]);
 const E=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)E.push([j,i]);const edge=(i,j)=>E.findIndex(([a,b])=>a===Math.min(i,j)&&b===Math.max(i,j));
 const action=P.map(p=>{const e=E.map(([a,b])=>edge(p[a],p[b]));return src.rows.map(q=>{const [type,i,j,k,a]=q.w,ii=p[i],jj=p[j];
  const w=type==='old'?(ii>jj?[type,ii,jj,e[k],e[a]]:[type,jj,ii,e[a],e[k]]):[type,Math.max(ii,jj),Math.min(ii,jj),p[k],e[a]];
  const id=src.witnesses.get(w.join());if(id===undefined)throw Error('pin action lacks a recovered observer');return id;});});
 for(const p of action)if(new Set(p).size!==src.rows.length)throw Error('pin action is not bijective');
 const seen=new Set(),singles=[];for(let i=0;i<src.rows.length;i++)if(!seen.has(i)){const orbit=new Set(action.map(p=>p[i]));for(const k of orbit)seen.add(k);singles.push({i,n:orbit.size});}
 function tuples(k){const pool=[];for(const {i}of singles){const seen=new Set(),stab=action.filter(p=>p[i]===i);for(let j=0;j<src.rows.length;j++)if(j!==i&&!seen.has(j)){
  for(const p of stab)seen.add(p[j]);if(k===2)pool.push([i,j]);else throw Error('unsupported');}}
  return pool;}
 return {permutations:P,action,singles,orderedPairs:tuples(2)};
}
module.exports={group};