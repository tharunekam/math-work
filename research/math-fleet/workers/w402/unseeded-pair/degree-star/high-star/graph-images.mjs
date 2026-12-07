function shapeOf(key,size) {
 const rows=Array(size).fill(0),degrees=Array(size).fill(0),atLeast=Array(22).fill(0);
 let edges=0,position=0;
 for(let j=1;j<size;j++) for(let i=0;i<j;i++,position++) if(key&(1n<<BigInt(position))){
  rows[i]|=1<<j;rows[j]|=1<<i;degrees[i]++;degrees[j]++;edges++;
 }
 for(let i=0;i<size;i++)for(let d=0;d<=degrees[i];d++)atLeast[d]|=1<<i;
 return {rows,degrees,edges,atLeast,sortedDegree:[...degrees].sort((a,b)=>b-a)};
}

function findPositiveImage(pattern,host,limit,stats) {
 const m=pattern.rows.length,n=host.rows.length;
 if(m>n||pattern.edges>host.edges||pattern.sortedDegree.some((d,i)=>d>host.sortedDegree[i]))return null;
 function count(value){value-=value>>>1&0x55555555;value=(value&0x33333333)+(value>>>2&0x33333333);return ((value+(value>>>4)&0x0f0f0f0f)*0x01010101)>>>24;}
 let steps=0;
 for(const swap of [0,1]){
  if(pattern.degrees[0]>host.degrees[swap]||pattern.degrees[1]>host.degrees[1-swap])continue;
  if((pattern.rows[0]&2)&&!(host.rows[0]&2))continue;
  const domain=Array(m),image=new Int8Array(m).fill(-1);
  let valid=true;
  for(let i=2;i<m;i++){
   const row=pattern.rows[i];let possible=host.atLeast[pattern.degrees[i]]&~3;
   if(row&1)possible&=host.rows[swap];
   if(row&2)possible&=host.rows[1-swap];
   if(!possible){valid=false;break;}
   domain[i]=possible;
  }
  if(!valid)continue;
  image[0]=swap;image[1]=1-swap;
  function assign(used,remaining){
   if(!remaining)return true;
   if(++steps>limit)return false;
   let best=-1,mask=0,min=23,rank=0,undone=remaining;
   while(undone){
    const bit=undone&-undone;undone^=bit;
    const i=31-Math.clz32(bit),candidates=domain[i]&~used,amount=count(candidates);
    if(!amount)return false;
    if(amount<min||(amount===min&&pattern.degrees[i]>rank)){
     min=amount;mask=candidates;best=i;rank=pattern.degrees[i];
    }
   }
   const rest=remaining^(1<<best);
   while(mask&&steps<=limit){
    const b=mask&-mask;mask^=b;const v=31-Math.clz32(b),undo=[];
    let near=pattern.rows[best]&rest,ok=true;
    while(near){
     const x=near&-near;near^=x;const j=31-Math.clz32(x);
     const old=domain[j],next=old&host.rows[v];
     if(!(next&~used&~b)){ok=false;break;}
     if(next!==old){undo.push([j,old]);domain[j]=next;}
    }
    image[best]=v;
    if(ok&&assign(used|b,rest))return true;
    image[best]=-1;
    for(const [j,old]of undo)domain[j]=old;
   }
   return false;
  }
  if(assign(3,((1<<m)-1)&~3)){stats.searchNodes+=steps;return [...image];}
 }
 stats.searchNodes+=steps;
 if(steps>limit)stats.exhausted++;
 return null;
}

export {shapeOf,findPositiveImage};
