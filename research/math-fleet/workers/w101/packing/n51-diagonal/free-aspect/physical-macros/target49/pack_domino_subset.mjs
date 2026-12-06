// Search for any subset of distinct k by 2k dominoes filling an integer rectangle.
// The first uncovered bottom-left cell determines a required lower tile corner.
// Every free horizontal run must be a sum of still usable tile widths.
// Each disconnected free component must have twice a sum of distinct label squares.
export function packDominoSubset(W,H,labels,cap=1000000,firstPiece=null){
 const col=new Uint16Array(W),stack=[],dead=new Set(),bits=new Map(labels.map(k=>[k,1n<<BigInt(k-1)]));
 const all=labels.reduce((m,k)=>m|bits.get(k),0n),ks=labels.slice().sort((a,b)=>b-a),widthLimit=(1n<<BigInt(W+1))-1n;
 let work=0,partial=false,deniedWidth=0,deniedArea=0,cacheHits=0,deep=0,solution=null;
 function availableHeights(){
  const best=new Uint16Array(W+1),stack=[];
  for(let j=0;j<=W;j++){const height=j<W?H-col[j]:0;let first=j;
   while(stack.length&&stack.at(-1)[1]>=height){const [start,old]=stack.pop();best[j-start]=Math.max(best[j-start],old);first=start;}
   if(height)stack.push([first,height]);
  }
  for(let w=W-1;w>0;w--)best[w]=Math.max(best[w],best[w+1]);return best;
 }
 function solve(avail,empty){
  if(++work>cap){partial=true;return false;}if(stack.length>deep)deep=stack.length;
  if(!empty){solution=stack.slice();return true;}
  let y=H,x=-1;for(let j=0;j<W;j++)if(col[j]<y){y=col[j];x=j;}
  let end=x+1;while(end<W&&col[end]===y)end++;
  const heights=availableHeights();let usable=0n;
  for(const k of ks){if(avail&bits.get(k)&&(k<=W&&heights[k]>=2*k||2*k<=W&&heights[2*k]>=k))usable|=bits.get(k);}
  avail=usable;
  const key=avail.toString(36)+':'+String.fromCharCode(...col);if(dead.has(key)){cacheHits++;return false;}
  const widths=new Set(),area=new Set(),levels=[...new Set(col)].filter(h=>h<H);
  for(const h of levels){let run=0;for(let j=0;j<=W;j++){if(j<W&&col[j]<=h){run++;}else if(run){widths.add(run);run=0;}}}
  let areaPart=0;for(let j=0;j<=W;j++){if(j<W&&col[j]<H)areaPart+=H-col[j];else if(areaPart){if(areaPart%2){deniedArea++;return false;}area.add(areaPart/2);areaPart=0;}}
  let reachable=1n;for(const k of ks){if(!(avail&bits.get(k))||k*k>empty/2)continue;reachable=(reachable|reachable<<BigInt(k)|reachable<<BigInt(2*k))&widthLimit;}
  for(const span of widths)if(!(reachable>>BigInt(span)&1n)){deniedWidth++;return false;}
  const maxArea=Math.max(...area),areaLimit=(1n<<BigInt(maxArea+1))-1n;let areas=1n;
  for(const k of ks)if(k*k<=maxArea&&(avail&bits.get(k)))areas=(areas|areas<<BigInt(k*k))&areaLimit;
  for(const a of area)if(!(areas>>BigInt(a)&1n)){deniedArea++;return false;}
  for(const k of ks){if(!(avail&bits.get(k))||2*k*k>empty)continue;
   for(const w of [2*k,k]){const h=3*k-w;if(x+w>end||y+h>H)continue;
    if(!stack.length&&firstPiece&&(k!==firstPiece[0]||w!==firstPiece[1]))continue;
    for(let j=x;j<x+w;j++)col[j]+=h;stack.push([k,x,y,w,h]);
    if(solve(avail^bits.get(k),empty-2*k*k))return true;stack.pop();for(let j=x;j<x+w;j++)col[j]-=h;
    if(partial)return false;
   }
  }
  if(dead.size<150000)dead.add(key);return false;
 }
 if(labels.some(k=>!Number.isSafeInteger(k)||k<1)||new Set(labels).size!==labels.length||W<1||H<1)throw Error("invalid rectangle inventory");
 solve(all,W*H);
 if(solution){const grid=new Uint8Array(W*H);let seen=0n;for(const [k,x,y,w,h]of solution){
  if(!bits.has(k)||seen&bits.get(k)||Math.min(w,h)!==k||Math.max(w,h)!==2*k||x<0||y<0||x+w>W||y+h>H)throw Error("bad domino");seen|=bits.get(k);
  for(let u=x;u<x+w;u++)for(let v=y;v<y+h;v++)if(grid[u+W*v]++)throw Error("overlap");
 }if(grid.some(v=>v!==1))throw Error("unfilled cell");}
 return {width:W,height:H,labels,firstPiece,status:solution?"WITNESS":partial?"PARTIAL":"EXHAUSTED",work,deep,deniedWidth,deniedArea,cacheHits,solution};
}
