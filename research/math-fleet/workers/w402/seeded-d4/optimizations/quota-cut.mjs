export function demandCut(g,depths,sideLimit=13){
 function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
 const n=g.length,full=(1<<n)-1,ds=g.map(pop),high=ds.reduce((m,d,i)=>m|(d>=4?1<<i:0),0),cap=ds.map((d,i)=>i<2?Math.max(0,2-d):g[i]&(3|high)?Math.max(0,3-d):n);
 const all=ds.flatMap((d,i)=>d<(i<2?2:3)?[i]:[]);if(!all.length||all.length>sideLimit)return null;
 const possible=[];
 for(const u of all){
  let eligible=(full&~(g[u]|1<<u));for(let i=0;i<n;i++)if(!cap[i])eligible&=~(1<<i);
  function scan(v,used,left){let row=g[v]&~used;if(left===1){eligible&=~row;return;}
   while(row&&eligible){const bit=row&-row;row^=bit;scan(31-Math.clz32(bit),used|bit,left-1);}
  }
  for(const k of depths)if(eligible)scan(u,1<<u,k);possible.push(eligible);
 }
 for(let bits=1;bits<(1<<all.length);bits++){
  const counts=Array(n).fill(0);let req=0,fresh=0,selected=0;
  for(let j=0;j<all.length;j++)if(bits&(1<<j)){const u=all[j];selected|=1<<u;req+=(u<2?2:3)-ds[u];fresh+=21-n;let row=possible[j];while(row){const bit=row&-row;row^=bit;counts[31-Math.clz32(bit)]++;}}
  const available=fresh+counts.reduce((sum,q,u)=>sum+Math.min(cap[u],q),0);
  if(available<req)return {selected,vertices:all.filter((u,j)=>bits&(1<<j)),demand:req,possible:available,fresh,cap,allowed:possible};
 }
 return null;
}
