// Exact first-axis event schedules, followed by coordinate recovery when a schedule finishes.
// The largest label is transposed to its shorter width; use that symmetry only on a square.
// The divided half-tables represent sums of unused k or k+1 widths, selecting each label at most once.
function recover(width,height,sched){const col=new Uint16Array(width),out=[],dead=new Set,work={nodes:0};function go(rem){work.nodes++;if(!rem)return true;let y=height,x=0;for(let c=0;c<width;c++)if(col[c]<y){y=col[c];x=c;}let e=x+1;while(e<width&&col[e]===y)e++;const key=rem+':'+String.fromCharCode(...col);if(dead.has(key))return false;for(let m=rem;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b),[k,start,w,h]=sched[i];if(start!==y||x+w>e)continue;for(let c=x;c<x+w;c++)col[c]+=h;out.push([k,x,y,w,h]);if(go(rem^b))return true;out.pop();for(let c=x;c<x+w;c++)col[c]-=h;}dead.add(key);return false;}const found=go(2**sched.length-1);return [found?out:null,work.nodes];}function eventBox(width,height,mask,cap,stripeFactory=null,rootBegin=0,rootEnd=Infinity){
 if(!Number.isInteger(rootBegin)||rootBegin<0||(!(Number.isInteger(rootEnd)||rootEnd===Infinity))||rootBegin>rootEnd)throw Error("Invalid initial-row range");
 let lastFinished=rootBegin-1,partialRoot=null,rangeDone=false;
 const ks=[];let m=BigInt('0x'+mask);for(let k=1;m;k++,m>>=1n)if(m&1n)ks.push(k);
 if(ks.length>26)throw Error('26-label limit');ks.reverse();const all=2**ks.length-1,masklimit=(2n<<BigInt(width))-1n,end=new Int16Array(height+1),trace=[],lastAt=new Map();let solution=null,complete=0,geoNodes=0,visits=0,roots=0,cut=false,pruned=0,lastMask=0,maxLevel=0;
 const stripe = stripeFactory && width % 2 === 0 && height % 2 === 0 ? stripeFactory(ks) : null;
 let fixedX = 0, fixedY = 0, stripeRejected = 0;
 const mid=ks.length>>1,lowMask=(1<<mid)-1, sh=Array.from({length:width+1},(_,k)=>BigInt(width-k));function table(z,r){let out=Array(1<<z.length);out[0]=r?1n<<BigInt(width):1n;for(let m=1;m<out.length;m++){let b=m&-m,k=BigInt(z[31-Math.clz32(b)]),x=out[m^b];out[m]=r?x|x>>k|x>>(k+1n):(x|x<<k|x<<(k+1n))&masklimit;}return out;}
 const L=table(ks.slice(0,mid),false),R=table(ks.slice(mid),true);function can(m,x){return !!(L[m&lowMask]&(R[m>>>mid]>>sh[x]));}
 function fill(y,gap,rem,start){if(!gap){
  if(y)return event(y,rem);
  const index=roots++;
  if(index<rootBegin)return false;
  if(index>=rootEnd){rangeDone=true;return false;}
  const ok=event(y,rem);
  if(cut)partialRoot=index;else if(!ok)lastFinished=index;
  return ok;
 }if(start>=ks.length||!can(rem&(-1<<start),gap))return false;
 let b,low=0,hi=0;for(let i=start;i<ks.length;i++){if(rem&(1<<i)&&ks[i]<=gap&&ks[i]<=height-y){hi+=ks[i]+1;low=ks[i];}}if(hi<gap||low===0||low>gap)return false;
 for(let i=start;i<ks.length;i++){b=1<<i;if(!(rem&b))continue;const k=ks[i];for(const w of[k,k+1]){if(w>gap||width===height&&i===0&&w===k+1)continue;let h=2*k+1-w;if(y+h>height)continue;
  const charge = h % 2 ? (y % 2 ? -w : w) / 2 : 0;
  if (stripe) { if (h % 2) fixedY += charge; else fixedX |= b; }
  end[y+h]+=w;trace.push([k,y,w,h]);if(fill(y,gap-w,rem^b,i+1))return true;trace.pop();end[y+h]-=w;
  if (stripe) { if (h % 2) fixedY -= charge; else fixedX ^= b; }
  if(cut||rangeDone)return false;}}
 return false;}
 function event(y,rem){if(++visits>cap){cut=true;return false;}if(trace.length>maxLevel)maxLevel=trace.length;if(stripe && !stripe(rem,fixedX,fixedY,y,trace)){stripeRejected++;return false;}let yy=y+1;while(yy<height&&!end[yy])yy++;if(yy===height){if(rem||end[height]!==width)return false;complete++;const [w,n]=recover(width,height,trace);geoNodes+=n;if(w){solution=w;return true;}return false;}
 if(!rem)return false;const k=ks[31-Math.clz32(rem&-rem)];if(k>height-yy){pruned++;return false;}
 let sum=0;for(let i=yy;i<height;i++){sum+=end[i];if(end[i]&&!can(rem,sum)){pruned++;return false;}}
 return fill(yy,end[yy],rem,0);}
 const found=fill(0,width,all,0);return {width,height,mask,status:found?'witness':cut?'partial':rangeDone||rootBegin>0?'range-exhausted':'excluded',rootBegin,rootEnd:Number.isFinite(rootEnd)?rootEnd:null,lastFinished,partialRoot,rangeDone,visits,roots,pruned,maxTilesInSomeSchedule:maxLevel,complete,geoNodes,solution,...(stripe?{stripeRejected}:{})};}

export {eventBox};
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const [side,mask,limit] = process.argv.slice(2);
 console.log(JSON.stringify(eventBox(Number(side),Number(side),mask,Number(limit))));
}
