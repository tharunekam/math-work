export function ordinalOfBottomEdge(side,tiles){
 const labels=tiles.map(t=>t[0]).sort((a,b)=>a-b),n=labels.length,largest=labels.at(-1),top=tiles.find(q=>q[0]===largest);
 const transpose=top[3]!==largest;
 const bottom=tiles.filter(t=>transpose?t[1]===0:t[2]===0).map(t=>[t[0],transpose?t[4]:t[3]]).sort((a,b)=>a[0]-b[0]);
 const count=Array.from({length:n+1},()=>new Float64Array(side+1));count[n][0]=1;
 for(let i=n-1;i>=0;i--){const k=labels[i];for(let w=0;w<=side;w++){
  count[i][w]=count[i+1][w]+(w>=k?count[i+1][w-k]:0)+(k!==largest&&w>k?count[i+1][w-k-1]:0);}}
 let rank=0,start=0,gap=side;
 for(const [label,actualWidth] of bottom){let matched=false;
  for(let j=start;j<n&&!matched;j++)for(const width of [labels[j],labels[j]+1]){
   if(width>gap||labels[j]===largest&&width!==largest)continue;
   if(labels[j]===label&&width===actualWidth){gap-=width;start=j+1;matched=true;break;}
   rank+=count[j+1][gap-width];
  }
  if(!matched)throw Error('Not in ordered lower boundary');
 }if(gap!==0||!Number.isSafeInteger(rank))throw Error('Invalid bottom row');
 return {rank,bottom,possible:count[0][side],transpose};
}
