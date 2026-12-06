/** Query directly known rectangle and square donors that fit a fixed raw
 * inventory. Each rectangle has an immutable ordinal in the supplied pool.
 * Square donors carry their exact historical mask as their identifier. */
export function fixedDonorPool(rectangles,squares){
 const byLow=Array.from({length:65536},()=>[]),areas=new Map();
 for(const [id,[a,b,h]]of rectangles.entries()){const m=BigInt("0x"+h);
   byLow[Number(m&65535n)].push([a,b,m,id]);}
 return (mask,side)=>{
   const low=Number(mask&65535n),no=~mask,pool=[],known=new Set(),flags=[];
   function add(a,b,m,id){const h=m.toString(16),key=a+"/"+b+"/"+h;if(known.has(key))return;
     known.add(key);pool.push([a,b,h,id]);flags.push(m);}
   for(let u=low;;u=(u-1)&low){for(const[a,b,m,i]of byLow[u])if(b<side&&!(m&no))add(a,b,m,i);if(!u)break;}
   for(const m of squares.filter(mask).survivors){let w=areas.get(m);
     if(!w){let area=0;for(let s=m;s;s^=s&-s){const k=(s&-s).toString(2).length;area+=k*(k+1);}
       w=Math.sqrt(area);if(!Number.isInteger(w))throw Error("non-square source");areas.set(m,w);}
     if(w<side)add(w,w,m,"square");
   }
   return {pool,flags};
 };
}
