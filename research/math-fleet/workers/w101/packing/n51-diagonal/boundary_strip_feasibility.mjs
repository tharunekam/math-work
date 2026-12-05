export function lowestEdgeStrip(side,labels,row,nodeCap=50000){
 const h=Math.min(...row.map(a=>a[2])),bottom=row.filter(r=>r[2]===h),higher=row.filter(r=>r[2]>h),other=higher.length?Math.min(...higher.map(r=>r[2])):side;
 const width=bottom.reduce((a,r)=>a+r[1],0),depth=other-h;
 const taken=new Set(row.map(r=>r[0])),ks=labels.filter(k=>!taken.has(k)&&k<=width),max=Math.max(...labels);
 if(ks.length>30)return {status:"partial",nodes:0};
 const available=(1<<ks.length)-1,floor=new Uint16Array(width),dead=new Set(),path=[];
 let nodes=0,limited=false;
 function dfs(m){
  if(++nodes>nodeCap){limited=true;return false;}
  let x=0;for(let i=1;i<width;i++)if(floor[i]<floor[x])x=i;const y=floor[x];if(y===depth)return true;
  let r=x+1;while(r<width&&floor[r]===y)r++;
  const key=m+":"+String.fromCharCode(...floor);if(dead.has(key))return false;
  for(let j=ks.length-1;j>=0;j--){if(!(m&(1<<j)))continue;const k=ks[j];
   for(let w=k;w<=k+(k===max?0:1);w++){const t=2*k+1-w;
    if(w>r-x||h+y+t>side)continue;floor.fill(Math.min(depth,y+t),x,x+w);path.push([k,x,h+y,w,t]);
    if(dfs(m^(1<<j)))return true;path.pop();floor.fill(y,x,x+w);if(limited)return false;
   }
  }
  dead.add(key);return false;
 }
 const ok=dfs(available);return {status:ok?"pass":limited?"partial":"excluded",width,depth,nodes,fill:ok?path:[]};
}
