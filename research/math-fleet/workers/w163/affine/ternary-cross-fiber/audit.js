'use strict';
function crossAudit(){
 const reps=[[0,0,0,12564],[0,0,7,14118],[0,0,1,13108],[0,7,1,13594],[0,1,1,13220],[0,1,2,13114],[1,1,1,13324],[1,1,2,13116],[1,2,4,13032]];
 const par=x=>{x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 const graph=(p,x,y)=>{if(x>y)[x,y]=[y,x];if(!x||x===y)return 0;return p>>((x===1)?y-2:2)&1};
 const edge=(x,y)=>1<<(4*x+y);
 let out=[],systems=0,matrices=0;
 for(const [a,b,t,want] of reps){
  const E=[];for(let d=1;d<4;d++)for(let x=0;x<4;x++)if(x<(x^d))for(let y=0;y<4;y++)if(y<(y^d)){
   const r=x^d,s=y^d,z=x^y,A=graph(a,x,r),B=graph(b,y,s),T=graph(t,z,z^d);
   E.push([[edge(x,y)^edge(r,y),A^T],[edge(x,s)^edge(r,s),A^T],[edge(x,y)^edge(x,s),B^T]]);
  }
  let direct=0,ie=0;
  for(let m=0;m<65536;m++){if(!E.some(ev=>ev.every(([q,v])=>par(q&m)===v)))direct++;matrices++;}
  for(let M=0;M<4096;M++){
   const basis=new Int32Array(16);let rank=0,bad=false;
   for(let i=0;i<12&&!bad;i++)if(M>>i&1)for(const [q,v] of E[i]){
    let row=q|(v<<16);for(let k=15;k>=0;k--)if(row>>k&1&&basis[k])row^=basis[k];
    if(row&65535){basis[31-Math.clz32(row&65535)]=row;rank++}else if(row){bad=true;break}
   }
   if(!bad)ie+=(par(M)?-1:1)*2**(16-rank);systems++;
  }
  if(direct!==want||ie!==want)throw Error(JSON.stringify({a,b,t,direct,ie,want}));out.push([a,b,t,direct]);
 }
 return {out,systems,matrices};
}
console.log(JSON.stringify(crossAudit()));
