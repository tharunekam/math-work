export function embeddingsInFixedAxis(side, input, swap, cap=700) {
 const rows=input.map(([k,x,y,w,h])=>swap?[k,y,x,h,w]:[k,x,y,w,h]);
 const events=Array.from(new Set([0,side,...rows.flatMap(t=>[t[1],t[1]+t[3]])])).sort((a,b)=>a-b);
 const layout=new Array(rows.length),found=[];
 let nodes=0,limited=false;
 function cross(i,previous){
  if(limited)return;
  const x=events[i],col=previous.slice();
  for(let a=0;a<rows.length;a++){const t=rows[a];if(t[1]+t[3]===x){const y=layout[a];for(let j=y;j<y+t[4];j++){if(col[j]!==a)throw Error('bad active row');col[j]=-1;}}}
  if(x===side){
   if(col.some(t=>t!==-1))throw Error('unclosed tile');
   const g=rows.map(([k,x,y,w,h],j)=>[k,x,layout[j],w,h]);
   found.push(g);
   if(found.length===cap)limited=true;
   return;
  }
  const starts=[];for(let a=0;a<rows.length;a++)if(rows[a][1]===x)starts.push(a);
  const used=new Set();
  function put(){
   if(limited)return;nodes++;
   const y=col.indexOf(-1);if(y<0){cross(i+1,col);return;}
   let end=y+1;while(end<side&&col[end]===-1)end++;
   for(const j of starts){if(used.has(j))continue;const h=rows[j][4];if(y+h>end)continue;
    used.add(j);col.fill(j,y,y+h);layout[j]=y;put();col.fill(-1,y,y+h);used.delete(j);if(limited)return;
   }
  }put();
 }
 cross(0,new Int16Array(side).fill(-1));
 return {nodes,limited,found};
}
export function canonicalBoard(s,tiles){
 let best=null;
 for(let f=0;f<8;f++){
  const t=tiles.map(([k,x,y,w,h])=>{if(f&4)[x,y,w,h]=[y,x,h,w];if(f&1)x=s-w-x;if(f&2)y=s-h-y;return[k,x,y,w,h];}).sort((a,b)=>a[0]-b[0]);
  const key=JSON.stringify(t);if(best===null||key<best)best=key;
 }
 return best;
}

export function topologyKey(side,tiles){
 let best=null;
 for(let flip=0;flip<8;flip++){
  const rows=tiles.map(([k,x,y,w,h])=>{if(flip&4)[x,y,w,h]=[y,x,h,w];if(flip&1)x=side-x-w;if(flip&2)y=side-y-h;return[x,x+w,y,y+h]});
  const xs=[...new Set(rows.flatMap(t=>t.slice(0,2)))].sort((a,b)=>a-b),ys=[...new Set(rows.flatMap(t=>t.slice(2)))].sort((a,b)=>a-b);
  const ix=new Map(xs.map((v,i)=>[v,i])),iy=new Map(ys.map((v,i)=>[v,i]));
  const rank=rows.map(([l,r,b,t])=>String.fromCharCode(ix.get(l)+36,ix.get(r)+36,iy.get(b)+36,iy.get(t)+36)).sort().join('');
  if(best===null||rank<best)best=rank;
 }
 return best;
}
