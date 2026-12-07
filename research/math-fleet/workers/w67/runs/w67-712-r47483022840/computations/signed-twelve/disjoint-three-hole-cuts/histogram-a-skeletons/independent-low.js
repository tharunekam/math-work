
function incomingOptions(degree,isolated){
  const result=[],target=isolated?24:22;
  for(let t=0;t<=2;t++)for(let q=0;q<=4;q++)for(let p=0;p<=6;p++){
    if(degree*(degree-1)/2+2*t+3*q+4*p===target)result.push({t,q,p});
  }
  return result;
}
function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
function canonicalLow(rows,types){
  const permutations=[[]],n=6;
  function walk(order,used){
    if(order.length===n){
      const image=Array(n);
      order.forEach((old,i)=>image[old]=i);
      const word=order.map((v,i)=>{
        let mask=0;for(let j=0;j<n;j++)if(rows[v]&(1<<j))mask|=1<<image[j];
        return String(types[v].iso)+":"+mask;
      }).join("/");
      if(best===null||word<best){best=word;bestOrder=order.slice();}
      return;
    }
    const degree=order.length<2?3:4;
    for(let v=0;v<n;v++)if(!(used&(1<<v))&&types[v].degree===degree){order.push(v);walk(order,used|(1<<v));order.pop();}
  }
  let best=null,bestOrder=null;walk([],0);return {key:best,order:bestOrder};
}
function lowTypes(){
  const result=[];
  const pairs=(degree,iso)=>incomingOptions(degree,iso);
  for(let isoT=0;isoT<=2;isoT++)for(let isoQ=0;isoQ<=4;isoQ++){
    if(isoT+isoQ>3)continue;
    const types=Array.from({length:6},(_,v)=>({degree:v<2?3:4,iso:v<2?Number(v<isoT):Number(v-2<isoQ)}));
    const options=types.map(({degree,iso})=>pairs(degree,iso).filter(({q})=>q<=(degree===4?3:4)));
    result.push({isoT,isoQ,types,options});
  }
  return result;
}
function enumerateLow(config) {
  const rows=Array(6).fill(0),inT=Array(6).fill(0),inQ=Array(6).fill(0),edges=[];
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)edges.push([i,j]);
  const orbit=new Map(),stats={isoT:config.isoT,isoQ:config.isoQ,nodes:0,exact:0,highCountFeasible:0,pairFeasible:0,canonical:0};
  const remainT=Array.from({length:16},()=>Array(6).fill(0)),remainQ=Array.from({length:16},()=>Array(6).fill(0));
  for(let idx=14;idx>=0;idx--){
    remainT[idx]=remainT[idx+1].slice();remainQ[idx]=remainQ[idx+1].slice();
    const [a,b]=edges[idx];
    (a<2?remainT:remainQ)[idx][b]++;(b<2?remainT:remainQ)[idx][a]++;
  }
  const highCache=new Map();
  function steps(index){
    stats.nodes++;
    if(index===edges.length){
      const data=config.types.map(({degree,iso},v)=>{
        const found=config.options[v].find(o=>o.t===inT[v]&&o.q===inQ[v]);
        return found?{...found,degree,iso}:null;
      });
      if(data.some(x=>!x))return;
      stats.exact++;
      const sumT=rows.slice(0,2).reduce((s,r)=>s+pop(r),0),sumQ=rows.slice(2).reduce((s,r)=>s+pop(r),0);
      const sumP=data.reduce((s,d)=>s+d.p,0),isoP=3-config.isoT-config.isoQ;
      const optI=incomingOptions(5,1),optS=incomingOptions(5,0);
      let feasible=false;
      function high(v,t,q,p){
        if(feasible||t>6-sumT||q>16-sumQ||p>30-sumP)return;
        if(v===6){if(t===6-sumT&&q===16-sumQ&&p===30-sumP)feasible=true;return;}
        for(const op of v<isoP?optI:optS)high(v+1,t+op.t,q+op.q,p+op.p);
      }
      const highKey=[sumT,sumQ,sumP,isoP].join(",");
      if(highCache.has(highKey))feasible=highCache.get(highKey);
      else{high(0,0,0,0);highCache.set(highKey,feasible);}
      if(!feasible)return;
      stats.highCountFeasible++;
      for(const [i,j]of edges){
        const endpoint=(rows[i]&(1<<j)?data[i].degree-1:0)+(rows[j]&(1<<i)?data[j].degree-1:0);
        let common=0;for(const r of rows)if((r&(1<<i))&&(r&(1<<j)))common++;
        const lower=data[i].iso||data[j].iso?4:2;
        if(endpoint+common+Math.min(data[i].p,data[j].p)<lower)return;
      }
      stats.pairFeasible++;
      const can=canonicalLow(rows,data);
      if(!orbit.has(can.key))orbit.set(can.key,{rows:rows.slice(),types:data});
      return;
    }
    const [a,b]=edges[index];
    const choices=[[-1,-1],[a,b],[b,a]];
    for(const [i,j]of choices){
      if(i>=0){
        if(pop(rows[i])>=config.types[i].degree)continue;
        rows[i]|=1<<j;(i<2?inT:inQ)[j]++;
      }
      let valid=true;
      for(let v=0;v<6;v++)if(!config.options[v].some(o=>o.t>=inT[v]&&o.q>=inQ[v]&&o.t<=inT[v]+remainT[index+1][v]&&o.q<=inQ[v]+remainQ[index+1][v])){valid=false;break;}
      if(valid)steps(index+1);
      if(i>=0){rows[i]^=1<<j;(i<2?inT:inQ)[j]--;}
    }
  }
  steps(0);stats.canonical=orbit.size;
  return {stats,orbits:[...orbit.values()]};
}

module.exports={lowTypes,enumerateLow};
