/** Pack one prescribed collection of distinct k-by-(k+1) oblongs into
 * two prescribed rectangular holes. At every branch choose a lowest
 * uncovered cell in the more constrained hole. Both orientations and all
 * remaining labels are tried. A definitive exclusion is returned only if
 * every branch completed before the node bound.
 */
export function packTwoHoles(sizes,mask,{limit=100000,areaSupport=true,cacheLimit=10000}={}) {
 const full=BigInt('0x'+mask),pieces=[];
 for(let p=full;p;p&=p-1n){const bit=p&-p,k=bit.toString(2).length;pieces.push({k,bit,area:k*(k+1)});}
 pieces.sort((a,b)=>b.k-a.k);
 const boards=sizes.map(([a,b])=>{const w=Math.min(a,b),h=Math.max(a,b);return {w,h,col:new Uint16Array(w),left:w*h};});
 if(boards.length!==2||boards.some(p=>p.w<1||p.h<1||p.h>65535)||pieces.reduce((s,p)=>s+p.area,0)!==boards[0].left+boards[1].left)throw Error('invalid exact paired holes');
 const span=Math.max(boards[0].w,boards[1].w),widthCap=(2n<<BigInt(span))-1n;
 const areaCap=Math.min(boards[0].left,boards[1].left),areaMask=(2n<<BigInt(areaCap))-1n;
 const widths=new Map([[0n,1n]]),areas=new Map([[0n,1n]]),labels=new Map(pieces.map(p=>[p.bit,p])),failed=new Set;
 const stats={nodes:0,widthPrunes:0,fitPrunes:0,areaPrunes:0,cacheHits:0,deepest:0};
 const trace=[];let stopped=false;
 function reachable(m,area){
   const memo=area?areas:widths;if(memo.has(m))return memo.get(m);
   const bit=m&-m,p=labels.get(bit),q=reachable(m^bit,area);
   const result=area?(q|(q<<BigInt(p.area)))&areaMask:(q|(q<<BigInt(p.k))|(q<<BigInt(p.k+1)))&widthCap;
   if(memo.size<(area?1000:10000))memo.set(m,result);
   return result;
 }
 function profile(b){
   let y=b.h,x=-1;for(let j=0;j<b.w;j++)if(b.col[j]<y){y=b.col[j];x=j;}
   if(x<0)return {x:-1,y,gap:0,runs:[],height:Array(b.w+1).fill(0)};
   let end=x;while(end<b.w&&b.col[end]===y)end++;
   const levels=[...new Set(b.col)].filter(r=>r<b.h),height=Array(b.w+1).fill(0),runs=new Set;
   // At each skyline event, the free intervals must be tiled by widths of
   // still-unused oblongs. These same intervals bound every available
   // rectangular placement in this hole.
   for(const z of levels){
     let w=0;
     for(let j=0;j<=b.w;j++){
       if(j<b.w&&b.col[j]<=z){w++;continue;}
       if(w){runs.add(w);height[w]=Math.max(height[w],b.h-z);}w=0;
     }
   }
   for(let w=b.w-1;w>=1;w--)height[w]=Math.max(height[w],height[w+1]);
   return {x,y,gap:end-x,runs:[...runs],height};
 }
 function go(rem){
   if(++stats.nodes>limit){stopped=true;return false;}
   stats.deepest=Math.max(stats.deepest,trace.length);
   if(!rem)return boards.every(b=>b.left===0);
   const ctx=boards.map(profile),use=[0n,0n],forced=[0,0],next=[[],[]];let flexible=0n;
   for(const p of pieces)if(rem&p.bit){
     const fit=ctx.map(z=>(z.height[p.k]??0)>=p.k+1||(z.height[p.k+1]??0)>=p.k);
     if(!fit[0]&&!fit[1]){stats.fitPrunes++;return false;}
     if(fit[0]&&fit[1])flexible|=p.bit;else forced[fit[0]?0:1]+=p.area;
     for(let s=0;s<2;s++)if(fit[s]){
       use[s]|=p.bit;const z=ctx[s],b=boards[s];
       for(const [w,h] of [[p.k,p.k+1],[p.k+1,p.k]])if(w<=z.gap&&h<=b.h-z.y)next[s].push({p,w,h});
     }
   }
   const needs=boards.map((b,s)=>b.left-forced[s]);
   if(needs.some(x=>x<0)){stats.areaPrunes++;return false;}
   const required=Math.min(...needs);
   if(areaSupport&&required>0&&!(reachable(flexible,true)&(1n<<BigInt(required)))){stats.areaPrunes++;return false;}
   for(let s=0;s<2;s++)if(boards[s].left){
     const reach=reachable(use[s],false);
     if(!next[s].length||ctx[s].runs.some(w=>!(reach&(1n<<BigInt(w))))){stats.widthPrunes++;return false;}
   }
   const chosen=!boards[0].left?1:!boards[1].left?0:next[0].length<=next[1].length?0:1;
   const b=boards[chosen],z=ctx[chosen],key=rem+'/'+String.fromCharCode(...boards[0].col)+'/'+String.fromCharCode(...boards[1].col);
   if(failed.has(key)){stats.cacheHits++;return false;}
   for(const {p,w,h} of next[chosen]){
     b.col.fill(z.y+h,z.x,z.x+w);b.left-=p.area;trace.push([chosen,p.k,z.x,z.y,w,h]);
     if(go(rem^p.bit))return true;
     trace.pop();b.left+=p.area;b.col.fill(z.y,z.x,z.x+w);if(stopped)return false;
   }
   if(failed.size<cacheLimit)failed.add(key);
   return false;
 }
 const ok=go(full);
 return {sizes:boards.map(b=>[b.w,b.h]),mask,status:ok?'witness':stopped?'partial':'excluded',stats,solution:ok?trace.slice():null};
}
