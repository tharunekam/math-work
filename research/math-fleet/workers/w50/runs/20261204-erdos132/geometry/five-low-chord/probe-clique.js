'use strict';
function lowChordProbeClique(M,probe) {
  const {mod,k,pins,labels,det,inv}=M,{x,y,words}=probe,p=pins[0],t=mod(x*x+k*y*y);
  const L=labels.map(a=>mod(a[0]+a[1]*x+a[2]*y+a[3]*t));
  if(new Set(L).size!==8||!L.every(Boolean))throw Error('degenerate probe');
  const e=pins[1].map((v,j)=>mod(v-p[j])),f=pins[2].map((v,j)=>mod(v-p[j])),id=inv(mod(2*k*det(e,f)));
  const points=words.map(w=>{const a=mod(L[w>>12]-L[(w>>9)&7]),b=mod(L[w>>12]-L[(w>>6)&7]);
    return [mod(k*mod(f[1]*a-e[1]*b)*id),mod((e[0]*b-f[0]*a)*id)];});
  if(new Set(points.map(v=>v.join(','))).size!==points.length)throw Error('duplicate valid word');
  const adj=points.map(p=>points.map(q=>L.includes(mod((p[0]-q[0])**2+k*(p[1]-q[1])**2))));
  let maximum=0;function visit(n,q){maximum=Math.max(maximum,n);for(let j=0;j<q.length&&n+q.length-j>maximum;j++)visit(n+1,q.slice(j+1).filter(i=>adj[i][q[j]]));}
  visit(0,points.map((_,i)=>i));return maximum;
}
module.exports={lowChordProbeClique};