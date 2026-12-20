// Conditional W102 q84 mixed-residual census; no unrestricted root result.
function census(){
 const P=[];for(let n=0;n<243;n++){let a=Array.from({length:5},(_,i)=>Math.floor(n/3**i)%3);if(a.find(x=>x!==0)===1)P.push(a)}
 const norm=a=>a.find(x=>x!==0)===2?a.map(x=>x*2%3):a;
 const id=a=>P.findIndex(b=>b.every((x,i)=>x===a[i]));
 const H=P.map(a=>{let h=[0,0,0,0];P.forEach((b,i)=>{if(a.reduce((s,x,j)=>s+x*b[j],0)%3===0)h[i>>>5]|=1<<(i&31)});return h});
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 const z=id([1,0,0,0,0]), out=[];
 for(let rank of [3,4]){
  const dirs=[[0,1,0,0,0],[0,0,1,0,0],rank===3?[0,1,1,0,0]:[0,0,0,1,0]],R=dirs.flatMap(d=>[0,1,2].map(a=>id(norm([a,...d.slice(1)]))));
  if(new Set(R).size!==9)throw Error("rays");
  const base=[0,0,0,0];for(let i of R)for(let w=0;w<4;w++)base[w]^=H[i][w];
  const C=P.map((_,i)=>i).filter(i=>!R.includes(i)), slices={};let total=0,size60=0,hits=0,named=0;
  for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++)for(let k=j+1;k<C.length;k++){
   const a=H[C[i]],b=H[C[j]],c=H[C[k]],x=base[0]^a[0]^b[0]^c[0],y=base[1]^a[1]^b[1]^c[1],u=base[2]^a[2]^b[2]^c[2],v=base[3]^a[3]^b[3]^c[3];
   for(let l=k+1;l<C.length;l++){total++;const d=H[C[l]],X=x^d[0],Y=y^d[1],U=u^d[2],V=v^d[3];if(pop(X)+pop(Y)+pop(U)+pop(V)!==60)continue;size60++;
    const slice=t=>pop(X&H[t][0])+pop(Y&H[t][1])+pop(U&H[t][2])+pop(V&H[t][3]);
    const inside=[C[i],C[j],C[k],C[l]].includes(z),sl=slice(z),key=Number(inside)+","+sl;slices[key]=(slices[key]||0)+1;
    if(inside?sl!==24:sl!==15&&sl!==21)continue;hits++;
    if(!R.every((t,j)=>slice(t)===(j<6?18:24)))continue;
    if([C[i],C[j],C[k],C[l]].every(t=>slice(t)===24))named++;
   }
  }
  out.push({rank,total,size60,hits,named,slices});
 }
 return out;
}
console.log(JSON.stringify(census(),null,2));
