function rebuildSevenPointDomainsA(roster){
 const pop=mask=>{let sum=0;for(let i=0;i<12;i++)sum+=mask>>i&1;return sum;};
 const degrees=[3,3,4,4,4,4,5];
 const subsets=Array.from({length:128},(_,word)=>({word,size:pop(word)}));
 const triples=subsets.filter(s=>s.size===3).map(s=>s.word),quads=subsets.filter(s=>s.size===4).map(s=>s.word);
 const triplesOf=quads.map(quad=>triples.filter(triple=>(triple&quad)===triple));
 const labels=Array.from({length:7},(_,v)=>1<<v);
 const results=[];
 for(const group of roster){
  const [ic,iq,ip]=group.isolates;
  const iso=Array.from({length:12},(_,v)=>v<2?v<ic:v<6?v<2+iq:v<6+ip);
  for(const marked of group.marked){
   const low=marked.rows;
   const lowOut=low.map((row,u)=>degrees[u]-pop(row));
   const lowIn=low.map((row,u)=>{
     let fork=degrees[u]*(degrees[u]-1)/2;
     for(let v=0;v<6;v++)if(low[v]&labels[u])fork+=degrees[v]-1;
     const result=((iso[u]?24:22)-fork)/4;
     if(!Number.isInteger(result)||result<0)throw Error("impossible primary marked input");return result;
   });
   const domains=[];
   for(let high=6;high<12;high++){
    const substituted=marked.holes.map(hole=>(hole&63)|((hole>>high&1)<<6));
    const holeSet=new Set(substituted.filter(mask=>pop(mask)===3));
    const needed=Array.from({length:6},(_,u)=>substituted.some(h=>(h&labels[u])&&(h&64))?2:4);
    const ceiling=needed.map(val=>val===2?9:10);
    const valid=[];
    for(let ternary=0;ternary<729;ternary++){
      let code=ternary;
      const rows=low.slice().concat(0),f0=10;let f=f0;
      let send=0,receive=0;
      for(let u=0;u<6;u++){
        const arc=code%3;code=(code-arc)/3;
        if(arc===1){rows[6]|=1<<u;send|=1<<u;}
        if(arc===2){rows[u]|=64;receive|=1<<u;f+=degrees[u]-1;}
      }
      const remainingIn=((iso[high]?24:22)-f)/4,remainingOut=5-pop(rows[6]);
      if(!Number.isInteger(remainingIn)||remainingIn<0||remainingOut<0||remainingIn+remainingOut>5)continue;
      const ordinary=new Set(),pairCount=Array(6).fill(0);
      let fail=false;
      for(const t of triples){
        let fork=false;
        for(let u=0;u<7;u++)if((t&labels[u])&&(rows[u]&(t^labels[u]))===(t^labels[u])){fork=true;break;}
        if(fork){
          if(holeSet.has(t)){fail=true;break;}
          if(t&64)for(let u=0;u<6;u++)if(t&labels[u])pairCount[u]++;
        }else if(!holeSet.has(t))ordinary.add(t);
      }
      if(fail||triplesOf.some(words=>words.every(t=>ordinary.has(t))))continue;
      for(let u=0;u<6&&!fail;u++){
        let determined=pairCount[u];
        if(rows[u]&64)determined+=degrees[u]-pop(rows[u]);
        if(rows[6]&labels[u])determined+=5-pop(rows[6]);
        const remainingLowSources=lowIn[u]-Number(Boolean(rows[6]&labels[u]));
        const maxExtra=Math.min(remainingLowSources,remainingIn);
        const minExtra=Math.max(0,remainingLowSources+remainingIn-5);
        if(determined+maxExtra<needed[u]||determined+minExtra>ceiling[u])fail=true;
      }
      if(!fail)valid.push({send,receive});
    }
    domains.push(valid);
   }
   const pairData=[];
   for(let u=0;u<6;u++)for(let v=u+1;v<6;v++){
    let known=0;
    const mask=labels[u]|labels[v],h=marked.holes.some(hole=>(hole&mask)===mask);
    for(let z=0;z<6;z++)if((low[z]&mask)===mask)known++;
    if(low[u]&labels[v])known+=degrees[u]-1;
    if(low[v]&labels[u])known+=degrees[v]-1;
    pairData.push({u,v,min:Math.max(0,(h?2:4)-known),max:(h?9:10)-known});
   }
   results.push({isolates:group.isolates,rows:low,holes:marked.holes,lowIn,lowOut,pairData,domains});
  }
 }
 return results;
}
module.exports=rebuildSevenPointDomainsA;
