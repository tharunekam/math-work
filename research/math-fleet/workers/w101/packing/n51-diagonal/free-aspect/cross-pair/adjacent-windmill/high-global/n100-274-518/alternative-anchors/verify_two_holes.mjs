/** An independent small oracle explicitly partitions the labels between the
 * two holes, then fills each board cell by cell in the selected inventory.
 */
export function verifyTwoHoles(pack,optional=null){
 let state=0x741cd1,positive=0,negative=0,nodes=0,tests=0,choices=0,optionalInventories=0;
 const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;};
 function word(labels){return labels.reduce((m,k)=>m|1n<<BigInt(k-1),0n).toString(16);}
 function one(w,h,ks){
   if(ks.reduce((v,k)=>v+k*(k+1),0)!==w*h)return false;
   const rows=Array(h).fill(0n),all=(1n<<BigInt(w))-1n;
   function go(rem){
     nodes++;if(!rem)return rows.every(q=>q===all);
     const y=rows.findIndex(q=>q!==all);if(y<0)return false;
     const gap=all^rows[y],x=(gap&-gap).toString(2).length-1;
     for(let i=0;i<ks.length;i++)if(rem&(1<<i))for(const a of [ks[i],ks[i]+1]){
       const b=2*ks[i]+1-a;if(x+a>w||y+b>h)continue;
       const m=((1n<<BigInt(a))-1n)<<BigInt(x);let fit=true;
       for(let j=y;j<y+b;j++)if(rows[j]&m){fit=false;break;}
       if(!fit)continue;
       for(let j=y;j<y+b;j++)rows[j]|=m;
       if(go(rem^(1<<i)))return true;
       for(let j=y;j<y+b;j++)rows[j]^=m;
     }
     return false;
   }
   return go((1<<ks.length)-1);
 }
 for(let r=0;r<480;r++){
   let ids,sizes;
   if(r%3===0){
     const k=1+rnd(4),j=7+rnd(3);ids=[k,k+1,j,j+1];
     sizes=[[k+1,2*(k+1)],[j+1,2*(j+1)]];
   }else{
     const n=3+rnd(4),used=new Set;
     while(used.size<n)used.add(1+rnd(8));ids=[...used];
     const assign=1+rnd(2**n-2),sum=[0,0];ids.forEach((k,i)=>sum[Number(Boolean(assign&(1<<i)))]+=k*(k+1));
     sizes=sum.map(area=>{const ds=[];for(let d=1;d*d<=area;d++)if(area%d===0)ds.push([d,area/d]);return ds[rnd(ds.length)];});
   }
   let ok=false;const possible=new Set;
   for(let m=1;m<2**ids.length-1&&(!ok||optional);m++){
     choices++;const a=[],b=[];ids.forEach((k,i)=>(m&(1<<i)?a:b).push(k));
     const fill=one(...sizes[0],a);
     if(fill&&b.every(k=>k<=Math.min(...sizes[1])&&k+1<=Math.max(...sizes[1])))possible.add(word(a));
     if(fill&&one(...sizes[1],b))ok=true;
   }
   if(optional){
     const partial=optional(sizes[0],sizes[1],word(ids),{limit:200000});
     const result=new Set(partial.placements.map(q=>q.mask));
     if(partial.status==='partial'||possible.size!==result.size||[...possible].some(k=>!result.has(k)))
       throw Error('optional inventory collection mismatch '+JSON.stringify({ids,sizes,partial,expected:[...possible]}));
     optionalInventories+=possible.size;
   }
   const result=pack(sizes,word(ids),{limit:100000});
   if(result.status!==(ok?'witness':'excluded'))throw Error('two-hole unrestricted oracle discrepancy '+JSON.stringify({ids,sizes,result,ok}));
   if(ok){
     const rows=result.sizes.map(([w,h])=>Array(h).fill(0n)),seen=new Set;
     for(const [s,k,x,y,w,h] of result.solution){
       if(seen.has(k)||!ids.includes(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||
         x+w>result.sizes[s][0]||y+h>result.sizes[s][1])throw Error('invalid positive rectangle');
       seen.add(k);const bits=((1n<<BigInt(w))-1n)<<BigInt(x);
       for(let j=y;j<y+h;j++){if(rows[s][j]&bits)throw Error('overlap');rows[s][j]|=bits;}
     }
     if(seen.size!==ids.length||rows.some((r,s)=>r.some(t=>t!==(1n<<BigInt(result.sizes[s][0]))-1n)))throw Error('uncovered positive cells');
     positive++;
   }else negative++;
   tests++;
 }
 return {tests,positive,negative,subsets:choices,cellNodes:nodes,...(optional?{optionalInventories}:{})};
}
