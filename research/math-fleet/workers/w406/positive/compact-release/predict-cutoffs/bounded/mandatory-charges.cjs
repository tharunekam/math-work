"use strict";
function profileLowerBounds(reader,math,pricesFor,ranks) {
 const map=new Map(ranks.selected),root={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},stack=[[root,null]];let args;reader.observe=(_,__,a)=>args=a;
 const stats={visited:0,auto:0,trials:0,successful:0,singleton_reject:0,one_additional_support_reject:0,mutually_disjoint_reject:0,unexplained_reject:0};
 const ceil=(a,b)=>(a+b-1n)/b,exp=z=>[7,13,17,19,31,61,89].find(e=>(1n<<BigInt(e))-1n>=z);
 while(stack.length){const [st,p]=stack.pop(),w=reader.step(st,p);stats.visited++;if(w.terminal)continue;
  for(let i=w.children.length-1;i>=0;i--)stack.push([w.children[i],w.z]);
  if(map.has(reader.index-1))continue;
  stats.auto++;const {b,H,eligible,rows,scale,floor,twice,mode}=args;
  function costs(z){
    const values=st.X.map(()=>floor),prices=new Map();
    for(const r of rows){if(r.q<z||!r.indices.length)continue;const mask=r.indices.reduce((n,j)=>n|1<<j,0);if(prices.has(mask))continue;
     const need=ceil(2n*scale,r.q-1n);prices.set(mask,{need,ix:r.indices});
     if(r.indices.length===1&&values[r.indices[0]]<need)values[r.indices[0]]=need;
    }
    const gains=[];for(const [mask,x]of prices){const diff=x.need-x.ix.reduce((n,i)=>n+values[i],0n);if(diff>0n)gains.push({mask,diff})}
    gains.sort((a,b)=>a.diff>b.diff?-1:a.diff<b.diff?1:0);
    let used=0,sum=0n;for(const g of gains){if(used&g.mask)continue;used|=g.mask;sum+=g.diff}
    const base=values.reduce((a,b)=>a+b,0n);return [base,base+(gains[0]?.diff??0n),base+sum];
  }
  for(let j=0;j<=12;j++){const z=j?eligible[j-1]?.q+1n:b+1n;if(!z)throw Error('Missing eligible rank');
   const e=exp(z),bounds=costs(z),passes=bounds.map(v=>math.budget(st,twice,scale,z,H,e,[0n,v]));
   stats.trials++;
   if(z===BigInt(w.z)){if(!passes[2])throw Error('Lower bound rejects an actual row');stats.successful++;break}
   if(!passes[0])stats.singleton_reject++;
   if(!passes[1])stats.one_additional_support_reject++;
   if(!passes[2])stats.mutually_disjoint_reject++;else stats.unexplained_reject++;
  }
 }
 return stats;
}
module.exports={profileLowerBounds};
