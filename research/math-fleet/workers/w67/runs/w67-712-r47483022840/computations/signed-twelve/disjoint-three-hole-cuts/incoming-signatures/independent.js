
function makePairChecker(types){
  const pop=Array(4096).fill(0);for(let m=1;m<4096;m++)pop[m]=pop[m>>1]+(m&1);
  const candidates=types.map((item,v)=>{
    const output=[];
    for(let a=0;a<4;a++)if(pop[a]===item.t)
      for(let b=0;b<16;b++)if(pop[b]===item.q)
        for(let c=0;c<64;c++)if(pop[c]===item.p){
          const mask=a|(b<<2)|(c<<6);
          if(!(mask&(1<<v)))output.push(mask);
        }
    return output;
  });
  return function eliminate(holes){
    const lower=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>holes.some(mask=>(mask&(1<<i))&&(mask&(1<<j)))?2:4));
    const domains=candidates.map(list=>list.slice());let iterations=0;
    for(;;){
      iterations++;
      let removed=0;
      for(let v=11;v>=0;v--){
        const next=[];
        for(const own of domains[v]){
          let minOut=0,maxOut=0,minSlack=0,maxSlack=0,feasible=true;
          for(let u=11;u>=0&&feasible;u--)if(u!==v){
            const uToV=(own>>u)&1;
            let minA=2,maxA=-1,minD=99,maxD=-1;
            for(const other of domains[u]){
              const vToU=(other>>v)&1;if(uToV&&vToU)continue;
              const common=pop[other&own];
              const slack=common+uToV*(types[u].degree-1)+vToU*(types[v].degree-1)-lower[v][u];
              if(slack<0||slack>4)continue;
              if(vToU<minA)minA=vToU;if(vToU>maxA)maxA=vToU;
              if(slack<minD)minD=slack;if(slack>maxD)maxD=slack;
            }
            if(maxA<0){feasible=false;break;}
            minOut+=minA;maxOut+=maxA;minSlack+=minD;maxSlack+=maxD;
            if(minOut>types[v].degree||minSlack>4)feasible=false;
          }
          if(feasible&&maxOut>=types[v].degree&&maxSlack>=4)next.push(own);
        }
        if(!next.length)return {excluded:true,iterations,vertex:v};
        removed+=domains[v].length-next.length;domains[v]=next;
      }
      if(!removed)return {excluded:false,iterations,sizes:domains.map(domain=>domain.length)};
    }
  };
}

module.exports={makePairChecker};
