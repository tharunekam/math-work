export const assemble350 = (base,trace,lookup)=>{let rows=[];
 for(let [word,src,j,ordinal,edges] of trace){
  const map=new Map(edges.map(([k,h])=>[k,lookup.get(k+','+h)])),out=[];
  for(const [k,x,y,tw,th] of base.geometry[2]){
   if(!map.has(k)){out.push([k,x,y,tw,th]);continue;}
   const [W,H,Q]=map.get(k),transpose=W!==tw;
   if(transpose?H!==tw||W!==th:W!==tw||H!==th)throw Error('macro extent');
   for(let [label,a,b,u,v] of Q){if(transpose){[a,b]=[b,a];[u,v]=[v,u];}out.push([label,x+a,y+b,u,v]);}
  }
  const seen=new Uint8Array(350*350),labels=new Set();
  for(const [k,x,y,u,v] of out){if(x<0||y<0||x+u>350||y+v>350||labels.has(k)||Math.min(u,v)!==k||Math.max(u,v)!==k+1)throw Error('invalid raw tile');labels.add(k);for(let b=y;b<y+v;b++)for(let a=x;a<x+u;a++)if(seen[350*b+a]++)throw Error('raw overlap');}
  if(seen.some(v=>v!==1)||[...labels].reduce((a,k)=>a|(1n<<BigInt(k-1)),0n).toString(16)!==word)throw Error('incomplete square');
  rows.push({side:350,mask:word,tiles:out,anchor:[src,j,ordinal],replacements:edges});
 }
 return rows;};
export const recoverSmallOblong = (W,H,keys,limit)=>{
 const high=new Int16Array(W),trail=[];let nodes=0;
 function fill(mask){
  if(!mask)return high.every(v=>v===H)?trail.slice():null;
  if(++nodes>limit)return null;
  let y=H,x=0;for(let i=0;i<W;i++)if(high[i]<y){y=high[i];x=i;}
  let end=x;while(end<W&&high[end]===y)end++;
  const gap=end-x;
  let reach=1n;for(let i=0;i<keys.length;i++)if(mask>>i&1){
    const k=keys[i];let next=reach;
    if(k+1<=H-y)next|=reach<<BigInt(k);
    if(k<=H-y)next|=reach<<BigInt(k+1);
    reach=next;
  }
  if(!(reach>>BigInt(gap)&1n))return null;
  for(let i=keys.length-1;i>=0;i--)if(mask>>i&1)for(let rot=0;rot<2;rot++){
   const k=keys[i],w=k+rot,h=k+1-rot;
   if(w>gap||y+h>H)continue;
   high.fill(y+h,x,x+w);trail.push([k,x,y,w,h]);const yes=fill(mask^(1<<i));if(yes)return yes;
   trail.pop();high.fill(y,x,x+w);if(nodes>limit)return null;
  }
  return null;
 }
 const found=fill((1<<keys.length)-1);return {nodes,capped:nodes>limit,found};
};
