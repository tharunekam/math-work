function basin(reference,numerator,denominator,inclusive,width,maskLo,maskHi){
  const N=reference.length,cap=Array.from({length:N},(_,i)=>Math.floor((numerator*(i+1)**3-(inclusive?0:1))/denominator));
  const original=new Set(reference),triple=new Int8Array(3*Math.max(reference[N-1],cap[N-1])+1);
  const pairs=[],points=[],seen=Array(width+1).fill(0),examples=[];
  let solutions=0,seeds=0;
  function fits(x){
    if(triple[3*x])return false;
    for(const a of points)if(triple[a+2*x])return false;
    for(const ab of pairs)if(triple[ab+x])return false;
    return true;
  }
  function enter(x){
    for(const ab of pairs)triple[x+ab]=1;
    for(const a of points)triple[2*x+a]=1;
    triple[3*x]=1;
    for(const a of points)pairs.push(x+a);
    pairs.push(2*x);points.push(x);
  }
  function leave(){
    const x=points.pop();pairs.length-=1+points.length;
    for(const ab of pairs)triple[x+ab]=0;
    for(const a of points)triple[2*x+a]=0;
    triple[3*x]=0;
  }
  function search(left,low){
    seen[width-left]++;
    if(left===0){
      const row=points.slice().sort((a,b)=>a-b);
      if(row.every((a,i)=>a<=cap[i])){
        solutions++;if(examples.length<8)examples.push(row);
      }
      return;
    }
    let high=cap[N-1];
    for(let j=0;j<N;j++){
      let need=j+1;for(const a of points)if(a<=cap[j])need--;
      if(need>left)return;
      if(need>0)high=Math.min(high,cap[j]-need+1);
    }
    for(let x=low;x<=high;x++)if(!original.has(x)&&fits(x)){
      enter(x);search(left-1,x+1);leave();
    }
  }
  for(let mask=maskLo;mask<maskHi;mask++){
    if(mask&1)continue;
    let removed=0;for(let v=mask;v;v&=v-1)removed++;
    if(removed!==width)continue;
    seeds++;
    for(let j=0;j<N;j++)if(!(mask&(1<<j)))enter(reference[j]);
    search(width,1);
    while(points.length)leave();
  }
  return {width,mask_range:[maskLo,maskHi],seeds,seen,solutions,examples};
}

const row=[0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714];
const first=Number(process.argv[2]||1),last=Number(process.argv[3]||8);
for(let width=first;width<=last;width++)console.log(JSON.stringify(basin(row,395,576,true,width,0,65536)));
