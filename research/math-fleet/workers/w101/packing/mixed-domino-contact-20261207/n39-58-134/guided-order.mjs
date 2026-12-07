export function guidedOrder(rows,initialSeed=1){
 let seed=initialSeed>>>0;
 function next(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 const n=rows.length,edges=Array.from({length:2},()=>Array.from({length:n},()=>[]));
 function op(axis,i,j,a,b){if(a&&!b)edges[axis][i].push(j);if(b&&!a)edges[axis][j].push(i)}
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const[,x,y,w,h]=rows[i],[,u,v,a,b]=rows[j],left=x+w<=u,right=u+a<=x,below=y+h<=v,above=v+b<=y;
   if(!left&&!right&&!above&&!below)throw Error("guide has overlap");
   op(0,i,j,left||below,right||above);op(1,i,j,left||above,right||below);
 }
 const orders=edges.map(E=>{
   const degree=new Uint8Array(n),ready=[],order=[];
   for(const out of E)for(const j of out)degree[j]++;
   for(let j=0;j<n;j++)if(!degree[j])ready.push(j);
   while(ready.length){const at=next()%ready.length,i=ready[at];ready[at]=ready.at(-1);ready.pop();order.push(i);for(const j of E[i])if(!--degree[j])ready.push(j)}
   if(order.length!==n)throw Error("guide cycle");return order;
 });
 return {plus:orders[0],minus:orders[1],turn:rows.map(([k,x,y,w])=>w-k)};
}
