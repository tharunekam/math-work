// Original floorplans are enumerated at a lower-left cell of minimum skyline height.
// The distinct boundary tiles meeting that horizontal line determine its integer side.
function roots(a,b,c) {
  if (!a) return b && -c % b === 0 ? [-c/b] : [];
  const d = b*b-4*a*c;
  if (d < 0) return [];
  if (!Number.isSafeInteger(d)) throw new Error("inexact discriminant");
  const s = Math.round(Math.sqrt(d));
  if(s*s!==d) return [];
  return [...new Set([-b+s,-b-s])].filter(x=>x%(2*a)===0).map(x=>x/(2*a));
}
function rectangleCases(m,gap) {
  const c0=m*(m+1)*(m+2)/3, ans=new Map(), seen=new Set();
  for (let r=1;r<=m;r++) {
    const lo=r*(r+1)/2,hi=r*(2*m-r+3)/2;
    for(let u=lo;u<=hi;u++){
      for(const t of roots(m-r*r,m*(m+2)-r*(2*u+gap),c0-u*(u+gap))){
        if(t<0||seen.has(t))continue;
        const w=r*t+u,h=w+gap;
        if(h<t+m+1||w<t+m)continue;
        if(w*h!==m*t*t+m*(m+2)*t+c0)throw Error("area mismatch");
        const counts=span=>{let arr=[];for(let j=1;j<=m;j++)if(j*t+j*(j+1)/2<=span && span<=j*t+j*(2*m-j+3)/2)arr.push(j);return arr};
        const xs=counts(w),ys=counts(h);
        if(!xs.length||!ys.length)continue;
        const all=m*(2*t+m+2);
        if(h*xs[0]+w*ys[0]>all||h*xs.at(-1)+w*ys.at(-1)<all)continue;
        seen.add(t);ans.set(t,{m,t,w,h,low:t+1,high:t+m,xc:xs,yc:ys});
      }
    }
  }
  return [...ans.values()].sort((a,b)=>a.t-b.t);
}
function symmetryKey(w,h,tiles) {
 let best=null;
 for(let s=0;s<(w===h?8:4);s++){
  let rows=tiles.map(([k,x,y,W,H])=>{
   if(s&4)[x,y,W,H]=[y,x,H,W];if(s&1)x=w-x-W;if(s&2)y=h-y-H;
   return [k,x,y,W,H];
  }).sort((a,b)=>a[0]-b[0]);
  let key=JSON.stringify(rows);if(best===null||key<best)best=key;
 }return best;
}
function enumerateRectangle(r,limit=250000,maximum=1000) {
  const {t,m,w,h}=r, ht=new Uint16Array(w), free=Array.from({length:m},()=>true), placement=[];
  const full=(1n<<BigInt(m))-1n, bitsByMask=new Map(), boardCut=(1n<<BigInt(Math.max(w,h)+1))-1n;
  let visits=0,pause=false,answer=null,pruned=0; const all=new Map();
  function sums(mask) {
    const was=bitsByMask.get(mask);if(was!==undefined)return was;
    let z=1n;
    for(let i=0;i<m;i++)if(free[i]){const k=t+i+1;z=(z|(z<<BigInt(k))|(z<<BigInt(k+1)))&boardCut;}
    if(bitsByMask.size<180000)bitsByMask.set(mask,z);return z;
  }
  function visit(mask,first) {
    if(visits>=limit){pause=true;return false}
    visits++;
    if(!mask){const key=symmetryKey(w,h,placement);if(!all.has(key))all.set(key,placement.map(v=>[...v]));if(all.size>=maximum){pause=true;return true}return false}
    let low=h,x=-1;const levels=new Set();
    for(let i=0;i<w;i++){if(ht[i]<low){low=ht[i];x=i}if(ht[i]<h)levels.add(ht[i])}
    let stop=x;while(stop<w&&ht[stop]===low)stop++;
    const lengths=sums(mask),okay=n=>((lengths>>BigInt(n))&1n)!==0n;
    for(const y of levels)if(!okay(h-y)){pruned++;return false}
    for(const y of levels){let len=0;for(let col=0;col<=w;col++){if(col<w&&ht[col]<=y)len++;else if(len){if(!okay(len)){pruned++;return false}len=0}}}
    for(let i=m-1;i>=0;i--)if(free[i]){
      let k=t+i+1;
      for(let flip=0;flip<2;flip++){let W=k+flip,H=k+1-flip;if(first&&w===h&&flip)continue;
        if(W>stop-x||H>h-low)continue;
        free[i]=false;ht.fill(low+H,x,x+W);placement.push([k,x,low,W,H]);
        if(visit(mask^(1n<<BigInt(i)),false))return true;
        placement.pop();free[i]=true;ht.fill(low,x,x+W);
        if(pause)return false;
      }
    }
    return false;
  }
  visit(full,true);
  return {t,m,w,h,visits,pruned,complete:!pause,solutions:[...all.values()]};
}
export { rectangleCases, enumerateRectangle };
