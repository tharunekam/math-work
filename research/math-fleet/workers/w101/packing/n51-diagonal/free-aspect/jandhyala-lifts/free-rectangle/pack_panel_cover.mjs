/** Look for complete square packings by enumerating disjoint physical panel
 * inventories. Each leaf invokes an independent exact coordinate solver. */
export function packCover(rows,target,side,bound,dual,checkCoordinates,{nodeCap=250000,leafCap=20000,eventCap=1000000}={}){
  const full=BigInt('0x'+target),bits=[];
  for(let q=full;q;q&=q-1n)bits.push(q&-q);
  const masks=rows.map(r=>BigInt('0x'+r[2])),allowed=bits.map(b=>masks.flatMap((m,i)=>m&b?[i]:[]));
  const [scale,prices]=dual;
  if(prices.length!==bits.length||scale<=0||masks.some(m=>(m&~full)!==0n))throw Error('Invalid target');
  const cost=m=>bits.reduce((sum,bit,i)=>sum+((bit&m)?prices[i]:0),0);
  const costs=masks.map(cost);
  if(costs.some(w=>w>scale))throw Error('Dual prices exceed a panel inequality');
  const scores=masks.map(m=>{let n=0;for(;m;m&=m-1n)n++;return n;});
  for(const a of allowed)a.sort((i,j)=>scores[j]-scores[i]);
  let nodes=0,leaves=0,eventNodes=0,limited=0,found=null,capped=false;const select=[];
  function search(rem,remainingCost){
    if(++nodes>nodeCap||leaves>=leafCap){capped=true;return;}
    if(!rem){
      leaves++;
      const blocks=select.map(i=>[i,rows[i][0],rows[i][1]]);
      const result=checkCoordinates(side,blocks,{cap:eventCap,reflectLargest:true});
      eventNodes+=result.visits;
      if(result.status==='partial')limited++;
      if(result.solution)found={panels:select.map(i=>[i,rows[i]]),solution:result.solution};
      return;
    }
    const slots=bound-select.length;
    if(slots<=0||remainingCost>slots*scale)return;
    let options=null,joint=[];
    for(let k=0;k<bits.length;k++)if(bits[k]&rem){
      const available=allowed[k].filter(i=>!(masks[i]&~rem));
      if(!available.length)return;
      let cover=0n;for(let i of available)cover|=masks[i];
      joint.push([bits[k],cover,available.length]);
      if(!options||available.length<options.length)options=available;
    }
    let blocked=0n,need=0;for(const [bit,cover]of joint.sort((a,b)=>a[2]-b[2])){
      if(!(bit&blocked)){blocked|=cover;if(++need>slots)return;}
    }
    for(const i of options){select.push(i);search(rem^masks[i],remainingCost-costs[i]);select.pop();if(found||capped)return;}
  }
  search(full,cost(full));return {bound,nodes,leaves,eventNodes,limited,complete:!capped&&!limited&&!found,found};
}