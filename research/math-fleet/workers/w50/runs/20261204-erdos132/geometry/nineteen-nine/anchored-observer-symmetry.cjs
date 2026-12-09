'use strict';
// Simultaneously relabel pins and the squared distances. Unused names may
// also be permuted; the observer solver tests the full common palette.
function group(A,rankCount){
 const n=A.length,used=new Set(A.flat().filter(c=>c>=0)),free=Array.from({length:rankCount},(_,i)=>i).filter(i=>!used.has(i));
 const actions=[],p=Array(n),taken=Array(n).fill(false);
 function visit(i,map,inverse){
  if(i===n){
   function assign(j,available){if(j===free.length){actions.push({pins:p.slice(),colors:map.slice()});return;}
    for(const c of available){map[free[j]]=c;assign(j+1,available.filter(k=>k!==c));}}
   assign(0,free);return;
  }
  for(let v=0;v<n;v++)if(!taken[v]){
   const f=map.slice(),g=inverse.slice();let valid=true;
   for(let j=0;j<i;j++){const a=A[i][j],b=A[v][p[j]];
    if(f[a]>=0&&f[a]!==b||g[b]>=0&&g[b]!==a){valid=false;break;}f[a]=b;g[b]=a;}
   if(valid){p[i]=v;taken[v]=true;visit(i+1,f,g);taken[v]=false;}
  }
 }
 visit(0,Array(rankCount).fill(-1),Array(rankCount).fill(-1));
 return actions;
}
function prefixTest(actions,order){
 const n=order.length,identity=Array.from({length:n},(_,i)=>i),g=actions.map(({pins,colors})=>{
  const source=Array(n);for(const i of identity)source[order.indexOf(pins[order[i]])]=i;
  return {source,colors};
 });
 return a=>{for(const {source,colors} of g)for(let i=0;i<a.length;i++){
   const j=source[i];if(j>=a.length)break;const b=colors[a[j]];
   if(a[i]>b)return false;if(a[i]<b)break;
 }return true;};
}
function expand(profiles,actions){
 const out=new Set();for(const word of profiles)for(const {pins,colors} of actions){
  const x=Array(pins.length);for(let i=0;i<pins.length;i++)x[pins[i]]=colors[Number(word[i])];out.add(x.join(''));
 }return [...out].sort();
}
module.exports={group,prefixTest,expand};
