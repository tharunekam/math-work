"use strict";
/** Test if k ordered points, with zero and m occupied, can avoid all positive-step four-term APs.
 * Only lower spans for strictly fewer than k points are used to prune a branch.
 * States choose the unassigned order position having the fewest allowed board sites.
 */
function spanSearch(k,m,span,options={}) {
  const pos=Array(k).fill(-1),used=new Uint8Array(m+1),ban=new Uint16Array(m+1);
  const triples=Array.from({length:m+1},()=>[]);
  for(let a=0;a<=m;a++)for(let d=1;a+3*d<=m;d++){const t=[a,a+d,a+2*d,a+3*d];
    for(let i=0;i<4;i++)triples[t[i]].push(t.filter((_,j)=>j!==i));}
  let nodes=0,dead=0,forced=0,depth=0,bailed=false,solution=null,branched=0;
  const cutoff=options.cutoff||Infinity;
  function mark(p,dir) {
    if(dir>0)used[p]=1;
    for(const [a,b,c] of triples[p]){
      if(used[a]&&used[b])ban[c]+=dir;
      if(used[a]&&used[c])ban[b]+=dir;
      if(used[b]&&used[c])ban[a]+=dir;
    }
    if(dir<0)used[p]=0;
  }
  function walk(n,lo,hi) {
    if(++nodes>cutoff){bailed=true;return true;}
    depth=Math.max(depth,n);
    if(n===k){solution=pos.slice();return true;}
    for(let iter=0;iter<2;iter++){
      for(let i=1;i<k-1;i++)if(pos[i]<0){
        let x=lo[i];
        for(let j=1;j<i;j++)x=Math.max(x,(pos[j]<0?lo[j]:pos[j])+span[i-j+1]);
        while(x<=hi[i]&&(used[x]||ban[x]))x++;
        if(x>hi[i]){dead++;return false;}lo[i]=x;
      }
      for(let i=k-2;i>=1;i--)if(pos[i]<0){
        let x=hi[i];
        for(let j=i+1;j<k-1;j++)x=Math.min(x,(pos[j]<0?hi[j]:pos[j])-span[j-i+1]);
        while(x>=lo[i]&&(used[x]||ban[x]))x--;
        if(x<lo[i]){dead++;return false;}hi[i]=x;
      }
    }
    let best=-1,opts=null,count=Infinity;
    for(let i=1;i<k-1;i++)if(pos[i]<0){
      let avail=0;
      for(let p=lo[i];p<=hi[i];p++){if(!used[p]&&!ban[p]){avail++;if(avail>=count)break;}}
      if(avail===0){dead++;return false;}
      if(avail<count){best=i;count=avail;}
    }
    opts=[];for(let p=lo[best];p<=hi[best];p++)if(!used[p]&&!ban[p])opts.push(p);
    if(count===1)forced++;else branched++;
    for(const p of opts) {
      const l=lo.slice(),h=hi.slice();
      for(let i=1;i<k-1;i++)if(pos[i]<0&&i!==best){
        if(i<best)h[i]=Math.min(h[i],p-span[best-i+1]);
        else l[i]=Math.max(l[i],p+span[i-best+1]);
      }
      pos[best]=p;mark(p,1);const stop=walk(n+1,l,h);mark(p,-1);pos[best]=-1;
      if(stop)return true;
    }
    return false;
  }
  pos[0]=0;pos[k-1]=m;mark(0,1);mark(m,1);
  const lo=new Uint8Array(k),hi=new Int16Array(k);
  for(let i=1;i<k-1;i++){lo[i]=span[i+1];hi[i]=m-span[k-i];}
  walk(2,lo,hi);
  return {k,m,nodes,dead,forced,branched,depth,bailed,solution};
}
module.exports={spanSearch};