function rectanglePacking(W,H,labels,limit=10000000) {
 const heights=new Int16Array(W),out=[],available=new Set(labels);let nodes=0,limited=false,solution=null;
 const order=labels.slice().sort((a,b)=>b-a);
 function visit(){
  if(nodes>=limit){limited=true;return;}nodes++;
  if(!available.size){if(heights.every(y=>y===H))solution=out.map(t=>t.slice());return;}
  let x=0;for(let j=1;j<W;j++)if(heights[j]<heights[x])x=j;
  const y=heights[x];let r=x+1;while(r<W&&heights[r]===y)r++;
  let possible=1n;
  for(const k of available){
   const old=possible;
   for(let w=k;w<=k+1;w++)if(2*k+1-w<=H-y)possible|=old<<BigInt(w);
  }
  if(!((possible>>BigInt(r-x))&1n))return;
  for(const k of order){if(!available.has(k))continue;
   for(let w=k;w<=k+1;w++){const h=2*k+1-w;
    if(x+w>r||y+h>H)continue;
    available.delete(k);out.push([k,x,y,w,h]);heights.fill(y+h,x,x+w);
    visit();heights.fill(y,x,x+w);out.pop();available.add(k);if(solution||limited)return;
   }
  }
 }
 if(labels.reduce((a,k)=>a+k*(k+1),0)!==W*H)throw Error('Wrong rectangular area');
 visit();return {status:solution?'packing':limited?'incomplete':'excluded',nodes,solution};
}
export {rectanglePacking};
