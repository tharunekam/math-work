// Reuse full 102-square boundaries from independent inventories. Rank each
// retained edge in the exact lower-row enumeration of the requested mask.
export function donorBoundaryRows(side,hex,boards){
 const target=BigInt('0x'+hex),labels=[];for(let r=target,i=1;r;r>>=1n,i++)if(r&1n)labels.push(i);
 const n=labels.length,largest=labels.at(-1),count=Array.from({length:n+1},()=>new Float64Array(side+1));count[n][0]=1;
 for(let i=n-1;i>=0;i--){const k=labels[i];for(let w=0;w<=side;w++)count[i][w]=count[i+1][w]+(w>=k?count[i+1][w-k]:0)+(k!==largest&&w>k?count[i+1][w-k-1]:0);}
 const chosen=new Map();
 for(const board of boards){const m=BigInt('0x'+board.mask),diff=(m^target).toString(2).replaceAll('0','').length;if(!diff)continue;
 const edge=[[],[],[],[]];for(const [k,x,y,w,h]of board.tiles){if(!x)edge[0].push([k,h]);if(x+w===side)edge[1].push([k,h]);if(!y)edge[2].push([k,w]);if(y+h===side)edge[3].push([k,w]);}
 for(const line of edge){if(line.some(([k,w])=>!(target&(1n<<BigInt(k-1)))||k===largest&&w!==largest))continue;line.sort((a,b)=>a[0]-b[0]);
  let gap=side,start=0,ord=0;
  for(const [label,width]of line){let hit=false;for(let i=start;i<n&&!hit;i++)for(const w of [labels[i],labels[i]+1]){
   if(w>gap||labels[i]===largest&&w!==largest)continue;
   if(labels[i]===label&&w===width){gap-=w;start=i+1;hit=true;break;}
   ord+=count[i+1][gap-w];}if(!hit)throw Error('Bad branch');}
  if(gap!==0)throw Error('Incomplete donor edge');const old=chosen.get(ord);
  if(!old||diff<old.difference)chosen.set(ord,{ordinal:ord,difference:diff,source:board.mask});
 }}
 return [...chosen.values()].sort((a,b)=>a.difference-b.difference||a.ordinal-b.ordinal);
}
