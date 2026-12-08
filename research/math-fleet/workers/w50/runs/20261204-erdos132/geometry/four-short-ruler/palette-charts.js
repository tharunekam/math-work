'use strict';
const G=require('../four-progression/four-new-charts.js');
const P=[0,1,2,4],old=[1,4,9,16],f=(a,u=0,v=0)=>[a,u,v,0],k=e=>e.join(),dedup=L=>[...new Map(L.map(e=>[k(e),e])).values()];
function charts(){
 const arr=[],four=P.map(j=>f(j*j,1,j)),O=old.map(s=>f(s));arr.push({case:'four',D:1,K:[...O,...four]});
 for(const i of P)for(const r of old){const S=P.map(j=>f(r+j*j-i*i,i-j));arr.push({case:'one-old',i,r,D:1,K:[...dedup([...O,...S]),f(0,0,1)]});}
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const m=P[i]+P[j],S=P.map(k=>f((2*k-m)**2,1));arr.push({case:'bisector',m,D:4,K:[...dedup([...old.map(r=>f(4*r)),...S]),f(0,0,1)]});}
 if(arr.some(c=>c.K.length!==8))throw Error('eight labels expected');return arr;
}
function admissible(K,C){for(let i=0;i<8;i++){if(G.equal(K[i],f(0),C))return false;for(let j=0;j<i;j++)if(G.equal(K[i],K[j],C))return false;}return true;}
function catalogue(z){
 const {D,K}=z,planes=[],lines=new Map(),points=new Map(),all=new Map();
 for(let a=0;a<8;a++)for(let b=0;b<8;b++){const X=G.plus(f(D),G.minus(K[a],K[b]));
  if(X.slice(1).every(v=>!v)&&K[a].slice(1).every(v=>!v)&&4*D*K[a][0]<=X[0]**2)continue;
  const L2=G.minus(G.plus(K[a],f(4*D)),G.scale(X,2)),L4=G.minus(G.plus(K[a],f(16*D)),G.scale(X,4));
  for(let t=0;t<8;t++)for(let u=0;u<8;u++){
   const C=G.chart([G.minus(K[t],L2),G.minus(K[u],L4)]);if(!C||!admissible(K,C))continue;const row={word:[a,b,t,u],X,L:K[a]};
   if(!C.length)planes.push(row);else if(C.length===1){const id=G.key(C);if(!lines.has(id))lines.set(id,{C,rows:[]});lines.get(id).rows.push(row);}
   else if(C.length===2){points.set(G.key(C),C);}else throw Error('two free coordinates only');
  }
 }
 const lineRows=[...lines.values()];for(let i=0;i<lineRows.length;i++)for(let j=0;j<i;j++){
  const C=G.chart([...lineRows[i].C,...lineRows[j].C]);if(C&&admissible(K,C))points.set(G.key(C),C);
 }
 return {planes,lines:lineRows,points:[...points.values()]};
}
module.exports={P,old,f,charts,admissible,catalogue};