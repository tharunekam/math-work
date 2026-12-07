/** Exact optional-inventory rectangle projection. The complementary hole
 * determines which labels are mandatory here. Each complete vertical schedule
 * is reconstructed in two dimensions before its inventory is passed on.
 */
export function optionalHole(size, other, word,{limit=50000,solutionLimit=Infinity,onPhysical=()=>false,swapAxes=false}={}){
 const ordered=size.slice().sort((a,b)=>a-b);if(swapAxes)ordered.reverse();
 const [W,H]=ordered,[U,V]=other.slice().sort((a,b)=>a-b);
 const supplied=BigInt('0x'+word),items=[];let required=0n,all=0n;
 for(let t=supplied;t;t&=t-1n){const raw=t&-t,k=raw.toString(2).length;
   const here=k<=Math.min(W,H)&&k+1<=Math.max(W,H),there=k<=U&&k+1<=V;
   if(!here&&!there)return {status:'excluded',reason:'tile-fits-neither',nodes:0,placements:[]};
   if(!here)continue;
   items.push({k,raw,area:k*(k+1),mandatory:!there});
 }
 items.sort((a,b)=>b.k-a.k);items.forEach((p,i)=>{p.bit=1n<<BigInt(i);all|=p.bit;if(p.mandatory)required|=p.bit;});
 const ends=new Int32Array(H+1),widthCap=(2n<<BigInt(W))-1n,cache=new Map([[0n,1n]]),dead=new Set,found=new Map,trace=[];
 const stats={nodes:0,roots:0,pruned:0,complete:0,xNodes:0,cacheHits:0};let capped=false,success=false;
 function widthSet(m){
   if(cache.has(m))return cache.get(m);const bit=m&-m,i=bit.toString(2).length-1;
   const old=widthSet(m^bit),k=BigInt(items[i].k),v=(old|(old<<k)|(old<<(k+1n)))&widthCap;
   if(cache.size<24000)cache.set(m,v);return v;
 }
 function recover(){
   const cols=new Uint16Array(W),done=new Set,layout=[];
   function step(rem){
     stats.xNodes++;if(!rem)return true;
     let y=H,x=-1;for(let j=0;j<W;j++)if(cols[j]<y){y=cols[j];x=j;}
     if(x<0)return false;let stop=x;while(stop<W&&cols[stop]===y)stop++;
     const key=rem+'/'+String.fromCharCode(...cols);if(done.has(key))return false;
     for(let m=rem;m;m&=m-1n){const bit=m&-m,i=bit.toString(2).length-1,[k,start,w,h]=trace[i];
       if(start!==y||x+w>stop)continue;
       cols.fill(y+h,x,x+w);layout.push([k,x,y,w,h]);if(step(rem^bit))return true;
       layout.pop();cols.fill(y,x,x+w);
     }
     if(done.size<100000)done.add(key);return false;
   }
   return step((1n<<BigInt(trace.length))-1n)?layout:null;
 }
 function check(rem,mask){
   if(rem&required)return;
   stats.complete++;const key=mask.toString(16);if(found.has(key))return;
   const tiles=recover();if(!tiles)return;
   const p={mask:key,tiles};found.set(key,p);success=Boolean(onPhysical(p));
   if(!success&&found.size>=solutionLimit)capped=true;
 }
 function fill(y,gap,rem,from,mask,usedArea){
   if(capped||success)return;
   if(!gap){if(!y)stats.roots++;event(y,rem,mask,usedArea);return;}
   const allowed=rem&(-1n<<BigInt(from));
   if(!(widthSet(allowed)&(1n<<BigInt(gap))))return;
   for(let i=from;i<items.length;i++){
     const p=items[i];if(!(rem&p.bit)||p.k>gap||p.k>H-y)continue;
     for(const w of [p.k,p.k+1]){const h=2*p.k+1-w;if(w>gap||y+h>H)continue;
       ends[y+h]+=w;trace.push([p.k,y,w,h]);
       fill(y,gap-w,rem^p.bit,i+1,mask|p.raw,usedArea+p.area);
       trace.pop();ends[y+h]-=w;if(capped||success)return;
     }
   }
 }
 function event(y,rem,mask,usedArea){
   if(++stats.nodes>limit){capped=true;return;}
   let next=y+1;while(next<H&&!ends[next])next++;
   if(next===H){if(ends[H]===W)check(rem,mask);return;}
   let mandatoryArea=0,usableArea=0,fit=0n;
   for(const p of items)if(rem&p.bit){
     if(p.k>H-next){if(p.mandatory){stats.pruned++;return;}continue;}
     fit|=p.bit;usableArea+=p.area;if(p.mandatory)mandatoryArea+=p.area;
   }
   const need=W*H-usedArea;
   if(need<mandatoryArea||need>usableArea){stats.pruned++;return;}
   const reachable=widthSet(fit);let sum=0,key=rem+'/'+next+'/';
   for(let j=next;j<=H;j++)if(ends[j]){
     key+=String.fromCharCode(j,ends[j]);if(j<H){sum+=ends[j];if(!(reachable&(1n<<BigInt(sum)))){stats.pruned++;return;}}
   }
   if(dead.has(key)){stats.cacheHits++;return;}const previous=stats.complete;
   fill(next,ends[next],rem,0,mask,usedArea);
   if(!capped&&!success&&stats.complete===previous&&dead.size<80000)dead.add(key);
 }
 fill(0,W,all,0,0n,0);
 return {status:success?'witness':capped?'partial':found.size?'enumerated':'excluded',
   size:[W,H],available:items.length,mandatory:items.filter(p=>p.mandatory).length,...stats,placements:[...found.values()]};
}
