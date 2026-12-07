'use strict';
const pop=new Uint8Array(1<<15);for(let i=1;i<pop.length;i++)pop[i]=pop[i&(i-1)]+1;
function localBasis(g,vertices){
  const n=vertices.length,tri=[],base=new Int16Array(n);
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    if(g.codeg[vertices[i]][vertices[j]]<11){base[i]|=1<<j;base[j]|=1<<i;}
    for(let k=0;k<j;k++)if(g.bits[1<<vertices[i]|1<<vertices[j]|1<<vertices[k]])tri.push(i|(j<<4)|(k<<8));
  }
  return{vertices,n,tri,base};
}
function rowSearch(L,allowed,low,target,alt,found){
  const n=L.n,deg=new Int8Array(n),fixed=new Uint16Array(n);
  let edges=0,nodes=0;
  for(let i=0;i<n;i++){deg[i]=pop[allowed[i]];if(deg[i]<low[i])return 0;edges+=deg[i];}
  const budget=edges/2-target;if(budget<0)return 0;
  const can=(i,j)=>deg[i]>low[i]&&deg[j]>low[j]&&!(fixed[i]>>j&1);
  function remove(code,left){const i=code>>4,j=code&15;allowed[i]^=1<<j;allowed[j]^=1<<i;deg[i]--;deg[j]--;branch(left);deg[i]++;deg[j]++;allowed[i]^=1<<j;allowed[j]^=1<<i;}
  function branch(left){
    nodes++;const used=new Uint16Array(n),freq=new Uint8Array(256);let minimum=4,sel=0,sel2=0,sel3=0,packing=0,forced=-1;
    for(const triple of L.tri){
      const i=triple&15,j=triple>>4&15,k=triple>>8,bi=1<<i,bj=1<<j,bk=1<<k;
      if(!(allowed[i]&bj)||!(allowed[i]&bk)||!(allowed[j]&bk))continue;
      const a=can(i,j),b=can(i,k),c=can(j,k),count=+a + +b + +c;if(!count)return;
      const ij=(i<<4)|j,ik=(i<<4)|k,jk=(j<<4)|k;
      if(a)freq[ij]++;if(b)freq[ik]++;if(c)freq[jk]++;
      if((!a||!(used[i]&bj))&&(!b||!(used[i]&bk))&&(!c||!(used[j]&bk))){
        if(++packing>left)return;
        if(a)used[i]|=bj;if(b)used[i]|=bk;if(c)used[j]|=bk;
      }
      if(count<minimum){minimum=count;sel=a?ij:b?ik:jk;sel2=a&&b?ik:c?jk:-1;sel3=a&&b&&c?jk:-1;if(count===1)forced=sel;}
    }
    if(minimum===4){if(left)throw Error('strict improvement');found(allowed);return;}
    if(alt){let p=forced;if(p<0){p=0;for(let i=1;i<256;i++)if(freq[i]>freq[p])p=i;}remove(p,left-1);
      if(forced<0){const u=p>>4,v=p&15;fixed[u]|=1<<v;branch(left);fixed[u]^=1<<v;}return;
    }
    const list=minimum===1?[sel]:minimum===2?[sel,sel2]:[sel,sel2,sel3];list.sort((a,b)=>freq[b]-freq[a]);
    for(const p of list){remove(p,left-1);fixed[p>>4]|=1<<(p&15);}
    for(const p of list)fixed[p>>4]^=1<<(p&15);
  }
  branch(budget);return nodes;
}
function fastRoots(g,id){
  const n=g.n,all=Array.from({length:n},(_,i)=>i),rows=[],st={flags:0,nodes:0,secondNodes:0,positive:0};
  for(let r=0;r<n;r++){
    const Q=all.filter(i=>i!==r),L=localBasis(g,Q),q=Q.length,rm=Array.from({length:q},(_,i)=>Q.reduce((s,v,j)=>s+(g.bits[1<<r|1<<Q[i]|1<<v]<<j),0)),map=all.map(v=>Q.indexOf(v));
    for(let i=0;i<q;i++)for(let j=0;j<i;j++){
      const O=1<<i|1<<j,N=((1<<q)-1)^O,allowed=L.base.slice(),floor=new Int8Array(q),first=[],second=[];
      for(let u=0;u<q;u++){if(N>>u&1)allowed[u]&=~(rm[u]&N);floor[u]=(N>>u&1?52:55)-g.degree[Q[u]];}
      const want=261-g.points.length,emit=dst=>v=>{if(v.some((mask,u)=>pop[mask]+(N>>u&1)>11))return;
        dst.push(g.pairs.map(([a,b])=>a===r||b===r?N>>map[a===r?b:a]&1:v[map[a]]>>map[b]&1).join(''));};
      st.flags++;st.nodes+=rowSearch(L,allowed,floor,want,false,emit(first));st.secondNodes+=rowSearch(L,allowed,floor,want,true,emit(second));first.sort();second.sort();
      if(first.join(',')!==second.join(','))throw Error('flag mismatch');
      if(first.length){st.positive+=first.length;rows.push([id,r,Q[i],Q[j],first]);}
    }
  }return{st,rows};
}
module.exports={localBasis,rowSearch,fastRoots,pop};
