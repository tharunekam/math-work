export function alternateOrders(tiles, random, bias, transposed=false) {
 const n=tiles.length,out=[Array.from({length:n},()=>[]),Array.from({length:n},()=>[])];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const a=tiles[i],b=tiles[j],choices=[];
  if(a[1]+a[3]<=b[1])choices.push([0,i,j,b[1]-a[1]-a[3]]);
  else if(b[1]+b[3]<=a[1])choices.push([0,j,i,a[1]-b[1]-b[3]]);
  if(a[2]+a[4]<=b[2])choices.push([1,i,j,b[2]-a[2]-a[4]]);
  else if(b[2]+b[4]<=a[2])choices.push([1,j,i,a[2]-b[2]-b[4]]);
  if(!choices.length)throw Error("source overlap");
  let z=0;
  if(choices.length===2){
   const margin=choices[0][3]-choices[1][3];
   z=random()<1/(1+Math.exp(Math.max(-80,Math.min(80,bias*margin+(transposed?0.4:-0.4)))))?1:0;
  }
  const [axis,from,to]=choices[z];out[axis][from].push(to);
 }
 const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 return out.map((arr,axis)=>{
  const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>tiles[a][1+axis]-tiles[b][1+axis]||a-b);
  const rank=new Int32Array(n);order.forEach((u,i)=>rank[u]=i);
  const reach=Array(n).fill(0n),input=Array.from({length:n},()=>[]),output=Array.from({length:n},()=>[]);
  for(let t=n-1;t>=0;t--){
   const u=order[t];arr[u].sort((a,b)=>rank[a]-rank[b]);
   for(const v of arr[u])if(!(reach[u]&bits[v])){output[u].push(v);input[v].push(u);reach[u]|=bits[v]|reach[v];}
  }
  return{order,output,input};
 });
}
export function minExtents(labels,orders){
 const n=labels.length,ext=[];
 for(const g of orders){const pos=new Int32Array(n);let max=0;for(const u of g.order){const p=pos[u]+labels[u];if(p>max)max=p;for(const v of g.output[u])if(p>pos[v])pos[v]=p;}ext.push(max);}
 return ext;
}