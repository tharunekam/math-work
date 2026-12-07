export function fourOblongSquares(rules,cap,maximumParent=cap, options={}) {
 const by=new Map();
 for(const [p,h] of rules){if(p>maximumParent)continue;const m=BigInt('0x'+h);
  if(m>>BigInt(cap))continue;if(!by.has(p))by.set(p,[]);by.get(p).push([m,h]);}
 const pairBank=new Map(),stat=[];
 for(const[p,base]of by){
  const candidates=base.slice();if(p<=cap)candidates.unshift([1n<<BigInt(p-1),null]);
  const u=new Map();let tested=0,compatible=0;
  for(let i=0;i<candidates.length;i++){
   const [a,h]=candidates[i],lo=Number(a&0xffffffffn)|0;
   for(let j=i+1;j<candidates.length;j++){
    const[b,k]=candidates[j];tested++;if((lo&(Number(b&0xffffffffn)|0))||a&b)continue;
    compatible++;const m=a|b;if(!u.has(m))u.set(m,[m,h,k]);
   }
  }
  pairBank.set(p,[...u.values()]);stat.push([p,base.length,tested,compatible,u.size]);
 }
 const out=new Map(),joins=[];
 for(const[p,a]of pairBank){
  const b=pairBank.get(p+1);if(!b)continue;
  let tried=0,hit=0;
  for(const[m,r,s]of a){const low=Number(m&0xffffffffn)|0;
   for(const[q,t,u]of b){tried++;if((low&(Number(q&0xffffffffn)|0))||m&q)continue;hit++;
    const mask=(m|q).toString(16);if(!out.has(mask))out.set(mask,[mask,2*(p+1),p,r,s,t,u]);
   }
  }
  joins.push([p,tried,hit]);
 }
 return {stat,joins,rows:[...out.values()]};
}
