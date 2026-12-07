function physicalRankMatching(n,U,layer,projective=true){
 const mod=v=>(v%n+n)%n,id=v=>v.reduce((a,b)=>n*a+mod(b),0),canon=v=>projective?Math.min(id(v),id(v.map(a=>-a))):id(v);
 const shell=new Set(layer.map(canon)),values=new Map;for(const v of U)values.set(canon(v),v.map(mod));
 const source=[],labels=[],targets=new Map,N=[];
 for(const [key,[a,b,c,d]]of values){
  const adj=[[a,b,c,d],[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c]];
  if(!projective)adj.push([-b,a,-d,c]);
  const e=adj.map(w=>{const t=canon(w);if(!targets.has(t))targets.set(t,targets.size);return targets.get(t);});
  source.push(N.length);labels.push(key);N.push(e);if(shell.has(key))source.push(N.length-1);
 }
 const L=new Int32Array(source.length).fill(-1),R=new Int32Array(targets.size).fill(-1),dist=new Int32Array(source.length);let matched=0;
 for(;;){let queue=[],free=false;dist.fill(-1);
  for(let j=0;j<L.length;j++)if(L[j]<0){queue.push(j);dist[j]=0;}
  for(let i=0;i<queue.length;i++){const j=queue[i];for(const t of N[source[j]]){const z=R[t];if(z<0)free=true;else if(dist[z]<0){dist[z]=dist[j]+1;queue.push(z);}}}
  if(!free)break;
  function grow(j){for(const t of N[source[j]]){const z=R[t];if(z<0||dist[z]===dist[j]+1&&grow(z)){R[t]=j;L[j]=t;return true;}}dist[j]=-1;return false;}
  for(let j=0;j<L.length;j++)if(L[j]<0&&grow(j))matched++;
 }
 const rows=new Map;for(let i=0;i<L.length;i++){const k=source[i],x=labels[k];if(!rows.has(x))rows.set(x,[]);rows.get(x).push(N[k].indexOf(L[i]));}
 return {pass:matched===source.length,src:values.size,extra:shell.size,matched,labels:matched===source.length?[...rows.entries()].sort((a,b)=>a[0]-b[0]):[]};
}
export {physicalRankMatching};
