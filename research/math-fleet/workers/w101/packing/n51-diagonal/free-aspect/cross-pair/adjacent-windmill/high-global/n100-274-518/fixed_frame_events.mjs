/** Event-coordinate search for a square with a prescribed interior or boundary
 * rectangle and up to 38 other rotatable rectangles. Both orientations of
 * every free rectangle are permitted. A complete one-dimensional schedule
 * is checked independently by an exact fixed-origin skyline reconstruction. */
function fixedFrameEvents(side, fixed, rest, {first=0,last=Infinity,eventLimit=Infinity,hints=[]}={}) {
  const boxes=rest.slice().sort((p,q)=>Math.min(q[1],q[2])-Math.min(p[1],p[2])||q[0]-p[0]);
  const n=boxes.length;
  if(n<1||n>38||fixed.some((p,i)=>{const [id,x,y,w,h]=p;return [id,x,y,w,h].some(z=>!Number.isSafeInteger(z))||
    x<0||y<0||w<=0||h<=0||x+w>side||y+h>side||fixed.slice(0,i).some(q=>x<q[1]+q[3]&&q[1]<x+w&&y<q[2]+q[4]&&q[2]<y+h);})||
    boxes.some(([,w,h])=>!Number.isInteger(w)||!Number.isInteger(h)||w<=0||h<=0||w>side||h>side)||
    new Set([...fixed.map(p=>p[0]),...boxes.map(p=>p[0])]).size!==n+fixed.length||
    fixed.reduce((a,p)=>a+p[3]*p[4],0)+boxes.reduce((a,b)=>a+b[1]*b[2],0)!==side*side)
    throw Error('Invalid physical fixed-frame problem');
  const half=n>>1,base=2**half,full=2**n-1,bit=boxes.map((_,i)=>2**i);
  const dirs=boxes.map(([,a,b])=>a===b?[[a,b]]:[[a,b],[b,a]]);
  const trunc=(2n<<BigInt(side))-1n;
  const shift=Array.from({length:side+1},(_,i)=>BigInt(side-i));
  const has=(mask,i)=>i<half?Boolean((mask%base)&bit[i]):Boolean(Math.floor(mask/base)&(1<<(i-half)));
  function table(start,end,backward) {
    const values=Array(2**(end-start));values[0]=backward?1n<<BigInt(side):1n;
    for(let m=1;m<values.length;m++){
      const b=m&-m,i=start+31-Math.clz32(b),prev=values[m^b];let next=prev;
      for(const [w]of dirs[i])next|=backward?prev>>BigInt(w):prev<<BigInt(w);
      values[m]=next&trunc;
    }
    return values;
  }
  const low=table(0,half,false),high=table(half,n,true);
  function can(mask,width,start=0) {
    let a=mask%base,b=Math.floor(mask/base);
    if(start<half)a&=-1<<start;else{a=0;b&=-1<<(start-half);}
    return Boolean(low[a]&(high[b]>>shift[width]));
  }
  const counts=Array.from({length:n+1},()=>new Float64Array(side+1));counts[n][0]=1;
  for(let i=n-1;i>=0;i--)for(let j=0;j<=side;j++){
    counts[i][j]=counts[i+1][j];
    for(const [w]of dirs[i])if(w<=j)counts[i][j]+=counts[i+1][j-w];
  }
  const ends=new Int32Array(side+1),trace=[],dead=new Set();
  let bottomWidth=side;
  for(const [,x,y,w,h]of fixed){if(y)ends[y]-=w;else bottomWidth-=w;ends[y+h]+=w;}
  const frameLevels=Array.from({length:side},(_,y)=>{
    const intervals=fixed.filter(p=>p[2]<=y&&y<p[2]+p[4]).map(p=>[p[1],p[1]+p[3]]).sort((a,b)=>a[0]-b[0]);
    const gaps=[];let last=0;for(const [a,b]of intervals){if(last<a)gaps.push(a-last);last=b;}
    if(last<side)gaps.push(side-last);return gaps;
  });
  let spatialPrunes=0;
  function widthsFit(y) {
    const gaps=frameLevels[y];if(gaps.length<2)return true;
    const active=trace.filter(t=>t[1]<=y&&y<t[1]+t[3]).map(t=>t[2]).sort((a,b)=>b-a);
    const b=gaps.slice();function go(k){if(k===active.length)return true;const seen=new Set();
      for(let i=0;i<b.length;i++)if(b[i]>=active[k]&&!seen.has(b[i])){seen.add(b[i]);b[i]-=active[k];
        if(go(k+1))return true;b[i]+=active[k];}return false;}
    return go(0);
  }
  let states=0,prunes=0,complete=0,recoveryStates=0,hits=0,ordinal=0,started=0,capped=false,solution=null;
  function recover() {
    const sky=new Uint16Array(side),schedule=[...trace,...fixed.map(([k,x,y,w,h])=>[k,y,w,h])],size=schedule.length;
    const used=new Uint8Array(size),out=[],failed=new Set();
    function go(left) {
      recoveryStates++;if(left===0)return true;
      let x=0,y=sky[0];for(let i=1;i<side;i++)if(sky[i]<y){x=i;y=sky[i];}
      let stop=x;while(stop<side&&sky[stop]===y)stop++;
      const key=String.fromCharCode(...used,...sky);if(failed.has(key))return false;
      const opts=[];for(let i=0;i<size;i++)if(!used[i]&&schedule[i][1]===y&&schedule[i][2]<=stop-x&&(i<n||x===fixed[i-n][1]))opts.push(i);
      if(hints.length)opts.sort((i,j)=>Number(hints.some(p=>p[0]===schedule[j][0]&&p[1]===x&&p[2]===y&&p[3]===schedule[j][2]))-
                                      Number(hints.some(p=>p[0]===schedule[i][0]&&p[1]===x&&p[2]===y&&p[3]===schedule[i][2])));
      for(const i of opts){const [id,unused,w,h]=schedule[i];
        used[i]=1;out.push([id,x,y,w,h]);sky.fill(y+h,x,x+w);
        if(go(left-1))return true;
        sky.fill(y,x,x+w);out.pop();used[i]=0;
      }
      failed.add(key);return false;
    }
    return go(size)?out:null;
  }
  function options(y,width,mask,start) {
    const out=[];
    for(let i=start;i<n;i++)if(has(mask,i))for(const [w,h]of dirs[i])
      if(w<=width&&y+h<=side)out.push([i,w,h]);
    if(hints.length)out.sort((a,b)=>Number(hints.some(p=>p[0]===boxes[b[0]][0]&&p[2]===y&&p[3]===b[1]))-
                                    Number(hints.some(p=>p[0]===boxes[a[0]][0]&&p[2]===y&&p[3]===a[1])));
    return out;
  }
  function fill(y,width,mask,start) {
    if(!width)return event(y,mask);
    if(width<0||width>side)return false;
    if(start===n||!can(mask,width,start))return false;
    for(const [i,w,h]of options(y,width,mask,start)){
      ends[y+h]+=w;trace.push([boxes[i][0],y,w,h]);
      if(fill(y,width-w,mask-bit[i],i+1))return true;
      trace.pop();ends[y+h]-=w;if(capped)return false;
    }
    return false;
  }
  function event(y,mask) {
    if(++states>eventLimit){capped=true;return false;}
    if(!widthsFit(y)){spatialPrunes++;return false;}
    let next=y+1;while(next<side&&!ends[next])next++;
    if(next===side){
      if(mask||ends[side]!==side)return false;
      complete++;solution=recover();return Boolean(solution);
    }
    if(!mask)return false;
    const a=mask%base,b=Math.floor(mask/base),i=a?31-Math.clz32(a&-a):half+31-Math.clz32(b&-b);
    if(Math.min(boxes[i][1],boxes[i][2])>side-next){prunes++;return false;}
    let sum=0,key=mask+':'+next+':';
    for(let z=next;z<=side;z++)if(ends[z]){
      key+=String.fromCharCode(z,ends[z]);sum+=ends[z];
      if(z<side&&(sum<0||sum>side||!can(mask,sum))){prunes++;return false;}
    }
    if(dead.has(key)){hits++;return false;}
    const before=complete,spatialBefore=spatialPrunes;
    if(fill(next,ends[next],mask,0))return true;
    // A rejected horizontal reconstruction depends on the full schedule.
    if(!capped&&before===complete&&spatialBefore===spatialPrunes&&dead.size<160000)dead.add(key);
    return false;
  }
  function bottom(width,mask,start) {
    if(!width){ordinal++;started++;return event(0,mask);}
    for(const [i,w,h]of options(0,width,mask,start)){
      const ways=counts[i+1][width-w];if(!ways)continue;
      if(ordinal>=last)return false;
      if(ordinal+ways<=first){ordinal+=ways;continue;}
      ends[h]+=w;trace.push([boxes[i][0],0,w,h]);
      if(bottom(width-w,mask-bit[i],i+1))return true;
      trace.pop();ends[h]-=w;if(capped)return false;
    }
    return false;
  }
  const found=bottom(bottomWidth,full,0);
  return {side,fixedCount:fixed.length,n,first,last:Number.isFinite(last)?last:null,available:counts[0][bottomWidth],
    started,nextUnexamined:ordinal-(capped||found?1:0),states,prunes,spatialPrunes,hits,complete,recoveryStates,
    status:found?'witness':capped?'partial':'excluded',solution};
}
export {fixedFrameEvents};