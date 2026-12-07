// Compatible with the native --legacy-stream first-row order: ascending labels, unturned then turned, and the largest label fixed unturned by diagonal reflection. The continuation searches a different interior tree, preserving all matchable rows. A memo entry is created only when a state has no possible complete projection; failures to assign x coordinates after a complete projection are never memoized against a different earlier history.
function recover(width,height,sched){const col=new Uint16Array(width),out=[],dead=new Set,work={nodes:0};function go(rem){work.nodes++;if(!rem)return true;let y=height,x=0;for(let c=0;c<width;c++)if(col[c]<y){y=col[c];x=c;}let e=x+1;while(e<width&&col[e]===y)e++;const key=rem+':'+String.fromCharCode(...col);if(dead.has(key))return false;for(let m=rem;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b),[k,start,w,h]=sched[i];if(start!==y||x+w>e)continue;for(let c=x;c<x+w;c++)col[c]+=h;out.push([k,x,y,w,h]);if(go(rem^b))return true;out.pop();for(let c=x;c<x+w;c++)col[c]-=h;}dead.add(key);return false;}const found=go(2**sched.length-1);return [found?out:null,work.nodes];}function eventsFrom(width,height,mask,cap,ordinalStart=0,span=Infinity,rows=null,perRootCap=Infinity,stripeFactory=null,windowFactory=null){
 const ks=[];let m=BigInt('0x'+mask);for(let k=1;m;k++,m>>=1n)if(m&1n)ks.push(k);
 if(ks.length>31)throw Error('31-label limit');ks.reverse();const all=2**ks.length-1,masklimit=(2n<<BigInt(width))-1n,end=new Int16Array(height+1),trace=[],lastAt=new Map();let solution=null,complete=0,geoNodes=0,visits=0,roots=0,cut=false,pruned=0,lastMask=0,maxLevel=0;
 const mid=ks.length>>1,lowMask=(1<<mid)-1, sh=Array.from({length:width+1},(_,k)=>BigInt(width-k));function table(z,r){let out=Array(1<<z.length);out[0]=r?1n<<BigInt(width):1n;for(let m=1;m<out.length;m++){let b=m&-m,k=BigInt(z[31-Math.clz32(b)]),x=out[m^b];out[m]=r?x|x>>k|x>>(k+1n):(x|x<<k|x<<(k+1n))&masklimit;}return out;}
 const L=table(ks.slice(0,mid),false),R=table(ks.slice(mid),true);function can(m,x){return !!(L[m&lowMask]&(R[m>>>mid]>>sh[x]));}
 const selected=rows===null?null:[...new Set(rows)].sort((a,b)=>a-b);
 if(selected&&selected.some(r=>!Number.isSafeInteger(r)||r<0))throw Error("invalid first-row ordinal");
 function selectedRange(lo,hi){
  if(selected===null)return true;
  let l=0,r=selected.length;while(l<r){const m=Math.floor((l+r)/2);if(selected[m]<lo)l=m+1;else r=m;}
  return l<selected.length&&selected[l]<hi;
 }
 if(!(perRootCap===Infinity||Number.isSafeInteger(perRootCap)&&perRootCap>=1))throw Error("invalid per-row budget");
 const stripe=stripeFactory&&width%2===0&&height%2===0?stripeFactory(ks):null;
 const window=windowFactory?.(ks);
 const indices=new Map(ks.map((k,i)=>[k,1<<i]));let stripeRejected=0;
 const deadStates=new Set,unfinished=[];let hits=0,ordinal=0,lastTried=null,rowStart=0,rowCut=false;
 function fill(y,gap,rem,start){if(!gap){if(!y)roots++;return event(y,rem);}if(start>=ks.length||!can(rem&(-1<<start),gap))return false;
 let b,low=0,hi=0;for(let i=start;i<ks.length;i++){if(rem&(1<<i)&&ks[i]<=gap&&ks[i]<=height-y){hi+=ks[i]+1;low=ks[i];}}if(hi<gap||low===0||low>gap)return false;
 for(let i=start;i<ks.length;i++){b=1<<i;if(!(rem&b))continue;const k=ks[i];for(const w of[k,k+1]){if(w>gap||i===0&&w===k+1)continue;let h=2*k+1-w;if(y+h>height)continue;
  end[y+h]+=w;trace.push([k,y,w,h]);if(fill(y,gap-w,rem^b,i+1))return true;trace.pop();end[y+h]-=w;if(cut)return false;}}
 return false;}
 function event(y,rem){if(++visits>cap){cut=true;return false;}if(visits-rowStart>perRootCap){cut=true;rowCut=true;return false;}if(trace.length>maxLevel)maxLevel=trace.length;
 if(stripe){let fixedX=0,fixedY=0;for(const [label,start,w,h]of trace){
  if(h%2)fixedY+=(start%2?-w:w)/2;else fixedX|=indices.get(label);}
  if(!stripe(rem,fixedX,fixedY,y,trace)){stripeRejected++;return false;}
 }let yy=y+1;while(yy<height&&!end[yy])yy++;if(yy===height){if(rem||end[height]!==width)return false;complete++;const [w,n]=recover(width,height,trace);geoNodes+=n;if(w){solution=w;return true;}return false;}
 if(!rem)return false;const k=ks[31-Math.clz32(rem&-rem)];if(k>height-yy){pruned++;return false;}
 let sum=0;for(let i=yy;i<height;i++){sum+=end[i];if(end[i]&&!can(rem,sum)){pruned++;return false;}}
 if(window&&!window.apply(yy,rem,end,can)){pruned++;return false;}
 let key=rem+':'+yy+':';for(let i=yy;i<=height;i++)if(end[i])key+=String.fromCharCode(i,end[i]);if(deadStates.has(key)){hits++;return false;}
 const before=complete,beforeStripes=stripeRejected,ok=fill(yy,end[yy],rem,0);
 // A history-sensitive rejection cannot certify the history-independent row cache.
 if(!ok&&!cut&&before===complete&&beforeStripes===stripeRejected&&deadStates.size<300000)deadStates.add(key);return ok;}
 const n=ks.length,count=Array.from({length:n+1},()=>new Float64Array(width+1));count[n][0]=1;
 for(let a=n-1;a>=0;a--){let i=n-1-a,k=ks[i];for(let gap=0;gap<=width;gap++){let v=count[a+1][gap];if(k<=gap)v+=count[a+1][gap-k];if(i!==0&&k+1<=gap)v+=count[a+1][gap-k-1];count[a][gap]=v;}}
 function rootsFrom(a,gap,rem){if(!gap){lastTried=ordinal++;roots++;rowStart=visits;const ok=event(0,rem);
  if(rowCut){unfinished.push(lastTried);rowCut=false;cut=false;}return ok;}for(let z=a;z<n;z++){let i=n-1-z,k=ks[i];for(const w of [k,k+1]){if(w>gap||i===0&&w!==k)continue;let cnt=count[z+1][gap-w];if(!cnt)continue;if(ordinal>=ordinalStart+span)return false;if(ordinal+cnt<=ordinalStart||!selectedRange(ordinal,ordinal+cnt)){ordinal+=cnt;continue;}let h=2*k+1-w;end[h]+=w;trace.push([k,0,w,h]);let yes=rootsFrom(z+1,gap-w,rem^(1<<i));if(yes)return true;trace.pop();end[h]-=w;if(cut)return false;}}return false;}
 const found=rootsFrom(0,width,all);return {available:count[0][width],first:ordinalStart,span:span===Infinity?null:span,rootsExhausted:roots-unfinished.length-((cut||found)?1:0),cacheHits:hits,width,height,mask,status:found?'witness':cut||unfinished.length?'partial':'excluded',visits,roots,pruned,maxTilesInSomeSchedule:maxLevel,complete,geoNodes,solution,...(selected?{selectedCount:selected.length,lastTried}: {}),...(perRootCap!==Infinity?{perRootCap,unfinished}: {}),...(stripe?{stripeRejected}: {}),...(window?{window:window.stats}: {})};}

export {eventsFrom};
if(process.argv[1]&&import.meta.url.endsWith(process.argv[1])){
 const [side,mask,budget,start,span]=process.argv.slice(2);
 console.log(JSON.stringify(eventsFrom(+side,+side,mask,+budget,+start,span===undefined?Infinity:+span)));
}
