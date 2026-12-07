export function reconstruct(record, entry) {
 const [orderID,hex]=entry,[p,q]=record.orders[orderID],keys=record.keys,n=keys.length,rotation=BigInt('0x'+hex);
 const rank=new Int16Array(n),result=new Array(n);
 q.forEach((k,i)=>{rank[k]=i;});
 for(let a=0;a<n;a++){
   const i=p[a];let x=0,y=0;
   for(let b=0;b<a;b++){
     const j=p[b],[,u,v,w,h]=result[j];
     if(rank[j]<rank[i])x=Math.max(x,u+w);else y=Math.max(y,v+h);
   }
   const turn=Number((rotation>>BigInt(i))&1n),k=keys[i];result[i]=[k,x,y,k+turn,k+1-turn];
 }
 return result;
}
