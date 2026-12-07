// Independent exact event/coordinate replay for the high-minimum domino inventory.
import {readFileSync} from 'node:fs';
function interval(low,high){let sum=0,counts={square:0,fit:0,balanced:0},rows=[];let squares=new Map;const max=Array.from({length:high-low+1},(_,i)=>2*(low+i)**2).reduce((a,b)=>a+b,0);for(let s=2;s*s<=max;s+=2)squares.set(s*s,s);
 for(let t=1;t<2**(high-low+1);t++){const g=t^(t>>>1),b=t&-t,k=low+31-Math.clz32(b);sum+=((g&b)?2:-2)*k*k;const s=squares.get(sum);if(!s)continue;counts.square++;const up=low+31-Math.clz32(g);if(2*up>s)continue;counts.fit++;
 let p=1n,o=0,ls=[];for(let j=g;j;j&=j-1){let l=low+31-Math.clz32(j&-j);ls.push(l);if(l&1){p|=p<<BigInt(l);o+=l;}}if(o%2||!(p&(1n<<BigInt(o/2))))continue;counts.balanced++;rows.push([s,(BigInt(g)<<BigInt(low-1)).toString(16),ls]);}
 return {counts,rows};}
function recover(width,height,sched){const col=new Uint16Array(width),out=[],dead=new Set,work={nodes:0};function go(rem){work.nodes++;if(!rem)return true;let y=height,x=0;for(let c=0;c<width;c++)if(col[c]<y){y=col[c];x=c;}let e=x+1;while(e<width&&col[e]===y)e++;const key=rem+':'+String.fromCharCode(...col);if(dead.has(key))return false;for(let m=rem;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b),[k,start,w,h]=sched[i];if(start!==y||x+w>e)continue;for(let c=x;c<x+w;c++)col[c]+=h;out.push([k,x,y,w,h]);if(go(rem^b))return true;out.pop();for(let c=x;c<x+w;c++)col[c]-=h;}dead.add(key);return false;}const found=go(2**sched.length-1);return [found?out:null,work.nodes];}function eventBox(width,height,mask,cap){
 const ks=[];let m=BigInt('0x'+mask);for(let k=1;m;k++,m>>=1n)if(m&1n)ks.push(k);
 if(ks.length>26)throw Error('26-label limit');ks.reverse();const all=2**ks.length-1,masklimit=(2n<<BigInt(width))-1n,end=new Int16Array(height+1),trace=[],lastAt=new Map();let solution=null,complete=0,geoNodes=0,visits=0,roots=0,cut=false,pruned=0,lastMask=0,maxLevel=0;
 function fill(y,gap,rem,start){if(!gap){if(!y)roots++;return event(y,rem);}if(start>=ks.length)return false;
 let b,low=0,hi=0;for(let i=start;i<ks.length;i++){if(rem&(1<<i)&&ks[i]<=gap&&ks[i]<=height-y){hi+=2*ks[i];low=ks[i];}}if(hi<gap||low===0||low>gap)return false;
 for(let i=start;i<ks.length;i++){b=1<<i;if(!(rem&b))continue;const k=ks[i];for(const w of[k,2*k]){if(w>gap||i===0&&w===2*k)continue;let h=3*k-w;if(y+h>height)continue;
  end[y+h]+=w;trace.push([k,y,w,h]);if(fill(y,gap-w,rem^b,i+1))return true;trace.pop();end[y+h]-=w;if(cut)return false;}}
 return false;}
 function event(y,rem){if(++visits>cap){cut=true;return false;}if(trace.length>maxLevel)maxLevel=trace.length;let yy=y+1;while(yy<height&&!end[yy])yy++;if(yy===height){if(rem||end[height]!==width)return false;complete++;const [w,n]=recover(width,height,trace);geoNodes+=n;if(w){solution=w;return true;}return false;}
 if(!rem)return false;const k=ks[31-Math.clz32(rem&-rem)];if(k>height-yy){pruned++;return false;}
 let val=0n,p=1n;for(let q=rem;q;q&=q-1){let v=ks[31-Math.clz32(q&-q)],w=BigInt(v);p=(p|(p<<w)|(p<<(2n*w)))&masklimit;}
 let sum=0;for(let i=yy;i<height;i++){sum+=end[i];if(end[i]&&!(p&(1n<<BigInt(sum)))){pruned++;return false;}}
 return fill(yy,end[yy],rem,0);}
 const found=fill(0,width,all,0);return {width,height,mask,status:found?'witness':cut?'partial':'excluded',visits,roots,pruned,maxTilesInSomeSchedule:maxLevel,complete,geoNodes,solution};}

const [lo,hi,cap,shard='0',count='1']=process.argv.slice(2).map(String);
if(!lo||!hi||!cap)throw Error('usage: node high_domino_replay.mjs low high budget [shard count]');
const [low,high,budget,index,parts]=[lo,hi,cap,shard,count].map(Number);
const {rows,counts}=interval(low,high);console.log(JSON.stringify({low,high,counts}));
for(let i=index;i<rows.length;i+=parts){const [s,h]=rows[i],r=eventBox(s,s,h,budget);
 console.log(JSON.stringify([s,h,r.status,r.visits,r.complete,r.geoNodes,r.solution]));}
