/** Extend a prescribed complete boundary into the square. The raw tiles
 * outside the edge have arbitrary integer origins and both orientations.
 * Failure exhausts every placement through the named strip height. */
function completeEdgeExtension(side,edge,labels,depth,{limit=3000,hints=[],requireCompletable=depth===side}={}) {
 const row=edge.slice().sort((a,b)=>a[1]-b[1]),sky=new Uint16Array(side),inUse=new Set();
 let pos=0;for(const [k,x,y,w,h]of row){if(y||x!==pos||inUse.has(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1)
   throw Error('Invalid complete boundary chain');inUse.add(k);sky.fill(h,x,x+w);pos+=w;}
 if(pos!==side)throw Error('Incomplete boundary');
 const raw=labels.filter(k=>!inUse.has(k)).sort((a,b)=>b-a),bits=raw.map((_,i)=>1n<<BigInt(i)),used=[],dead=new Set();
 const all=(1n<<BigInt(raw.length))-1n,clip=(2n<<BigInt(side))-1n,widthMemo=new Map();
 function possible(mask,length){let q=widthMemo.get(mask);if(q===undefined){q=1n;for(let i=0;i<raw.length;i++)if(mask&bits[i]){
    const b=BigInt(raw[i]);q=(q|(q<<b)|(q<<(b+1n)))&clip;}if(widthMemo.size<20000)widthMemo.set(mask,q);}
   return Boolean(q&(1n<<BigInt(length)));}
 let nodes=0,capped=false,solution=null,best=0,heightPrunes=0,slabPrunes=0,fitPrunes=0;
 function shapeFits(mask){
   const profile=[];let a=0;
   for(let x=1;x<=side;x++)if(x===side||sky[x]!==sky[a]){profile.push([x-a,sky[a]]);a=x;}
   const levels=[...new Set(profile.map(p=>p[1]))],can=z=>possible(mask,z);
   for(const y of levels)if(!can(side-y)){heightPrunes++;return false;}
   for(const y of levels){if(y===side)continue;let gap=0,union=0;
     for(const [width,floor]of profile){if(floor<=y)gap+=width;
       else if(gap){union+=gap;if(!can(gap)||!can(union)){slabPrunes++;return false;}gap=0;}}
     if(gap){union+=gap;if(!can(gap)||!can(union)){slabPrunes++;return false;}}
   }
   const i=raw.findIndex((_,j)=>mask&bits[j]);if(i<0)return false;const k=raw[i];
   for(const [width,height]of [[k,k+1],[k+1,k]]){let run=0;for(const [w,y]of profile){
     run=y+height<=side?run+w:0;if(run>=width)return true;}}
   fitPrunes++;return false;
 }
 function go(mask){
   if(++nodes>limit){capped=true;return false;}
   let x=0,y=sky[0];for(let i=1;i<side;i++)if(sky[i]<y){x=i;y=sky[i];}
   best=Math.max(best,y);if(y>=depth&&(!requireCompletable||!mask||shapeFits(mask))){solution=used.map(p=>p.slice());return true;}
   let end=x+1;while(end<side&&sky[end]===y)end++;if(!possible(mask,end-x))return false;
   if(requireCompletable&&!shapeFits(mask))return false;
   const key=mask+':'+String.fromCharCode(...sky);if(dead.has(key))return false;
   const options=[];for(let i=0;i<raw.length;i++)if(mask&bits[i])for(const w of [raw[i],raw[i]+1]){
    const h=2*raw[i]+1-w;if(x+w<=end&&y+h<=side)options.push([i,w,h]);}
   if(hints.length)options.sort((a,b)=>Number(hints.some(p=>p[0]===raw[b[0]]&&p[1]===x&&p[2]===y&&p[3]===b[1]))-
                                      Number(hints.some(p=>p[0]===raw[a[0]]&&p[1]===x&&p[2]===y&&p[3]===a[1])));
   for(const [i,w,h]of options){sky.fill(y+h,x,x+w);used.push([raw[i],x,y,w,h]);
    if(go(mask^bits[i]))return true;used.pop();sky.fill(y,x,x+w);if(capped)return false;}
   if(dead.size<25000)dead.add(key);return false;
 }
 const found=go(all);return {status:found?'extension':capped?'partial':'excluded',depth,best,nodes,heightPrunes,slabPrunes,fitPrunes,solution};
}
export {completeEdgeExtension};