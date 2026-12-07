// Enumerate complete eventual temporal cycles of left-ended moving prefixes.
export function recurrentPrefix(limit,cutoffs=[8,16,32,64,256,1024,4096,16384,65536]){
  let branches=[{a:[0],b:[1],tail:[1]}], longest=1, all=[];
  for(let width=2;width<=limit;width++){
    const next=[];
    for(const {a,b,tail} of branches){
      const p=b.length;
      function word(start){let s=start,out=[];for(let t=0;t<p;t++){out.push(s);s=a[t]^(b[t]|s);}return [out,s];}
      const z=word(0),o=word(1);
      const options=[];
      if(z[1]===0)options.push(z[0]);
      if(o[1]===1)options.push(o[0]);
      if(!options.length)options.push(z[0].concat(o[0]));
      for(const c of options){
        let nt=[],nb=[];for(let t=0;t<c.length;t++){
          const i=t%p, j=(t+1)%c.length;
          if(c[j] !== (a[i]^(b[i]|c[t])))throw Error('recurrence');
          nb.push(b[i]);nt.push(c[t]?tail[i]+1:0);longest=Math.max(longest,nt[t]);
        }
        next.push({a:nb,b:c,tail:nt});
      }
    }
    branches=next;
    if(cutoffs.includes(width))all.push({width,orbits:branches.length,maxPeriod:Math.max(...branches.map(z=>z.b.length)),maxBlackRun:longest});
  }return all;
}
function cap(r,w,h){const bit=i=>(r>>>((i%w+w)%w))&1;for(let j=-h;j<=h-2;j++)if(!bit(j))return false;return !!(bit(h-1)||bit(h));}
function step(r,w){const m=2**w-1;return (((r<<1 |r>>>(w-1))^(r|(r>>>1|(r&1)<<(w-1))))&m)>>>0;}
function auditRings(w){let n=0,sharp={},rawMax=0;for(let x=0;x<2**w-1;x++){let rows=[x];for(let i=0;i<12;i++)rows.push(step(rows[i],w));for(let h=2;h<=Math.floor((w-1)/2);h++){if(!cap(x,w,h))continue;for(let k=2;k<=Math.floor((w-1)/2);k++)if(cap(rows[h+1],w,k)){n++;rawMax=Math.max(k,rawMax);if(k>4)throw Error('invalid bound');if(k===4&&!sharp[h])sharp[h]={period:w,initialBitsLowFirst:x.toString(2).padStart(w,'0').split('').reverse().join('')};}}}return {period:w,capPairs:n,largestK:rawMax,sharp};}
function auditStable(w){const top=2**w-1,half=2**(w-1),next=new Int32Array(half),deg=new Int32Array(half);for(let i=0;i<half;i++){let s=2*i+1,t=(((s<<2)^((s<<1)|s))&top)>>>1;next[i]=t;deg[t]++;}const que=[];for(let i=0;i<half;i++)if(!deg[i])que.push(i);for(let i=0;i<que.length;i++)if(--deg[next[que[i]]]===0)que.push(next[que[i]]);let maxBlackRun=0,maxPeriod=0,orbits=0;for(let i=0;i<half;i++)if(deg[i]){orbits++;let v=i,p=0;while(deg[v]){p++;deg[v]=0;let s=2*v+1,run=0;for(let j=0;j<w;j++){run=(s&(1<<j))?run+1:0;maxBlackRun=Math.max(maxBlackRun,run);}v=next[v];}maxPeriod=Math.max(maxPeriod,p);}return {width:w,orbits,maxPeriod,maxBlackRun};}
const widths=[8,16,32,64,256,1024,4096,16384,65536,262144,1000000];
const complete=recurrentPrefix(1000000,widths);
const smallWidths=Array.from({length:18},(_,j)=>j+2);
const small=smallWidths.map(auditStable);
if(JSON.stringify(small)!==JSON.stringify(recurrentPrefix(19,smallWidths)))throw Error('graph mismatch');
const rings=[12,13,14,15,16].map(auditRings);
console.log(JSON.stringify({complete,small,rings},null,2));
