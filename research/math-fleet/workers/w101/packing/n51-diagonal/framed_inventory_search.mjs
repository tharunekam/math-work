// Search a fixed square inventory after placing its four distinct corner tiles.
// Rotate the smallest corner to bottom-left; reflect across the diagonal to make its horizontal side the shorter one.
// Initial corner placements are ordered by top-right, top-left, bottom-right labels and a three-bit orientation code.
// Two monotone profiles, floor and ceiling, delimit the region left at each column. Full scan lines between profile breakpoints
// impose independent subset sums of remaining widths. Among every lowest floor valley or highest ceiling recess, consider
// both left- and right-anchored choices and branch on the smallest complete choice set. No piece can overhang the selected
// row segment since its neighbors are higher on the floor, lower on the ceiling, full columns, or square boundaries.
// Results concern only the requested corner class and frame interval. The limit counts search states, not elapsed time.
function framedSquare(side,labels,cornerLabel,cap,seed=0,firstFrame=0,numberFrames=Infinity) {
 const ks=[...labels].sort((a,b)=>a-b), n=ks.length,all=2**n-1; if(n>31||ks.reduce((s,k)=>s+k*(k+1),0)!==side*side)throw Error('bad input');
 const mid=n>>1,lo=(1<<mid)-1,up=(1n<<BigInt(side+1))-1n,sh=Array.from({length:side+1},(_,i)=>BigInt(side-i));
 function table(kk,r){let a=Array(1<<kk.length);a[0]=r?1n<<BigInt(side):1n;for(let m=1;m<a.length;m++){let b=m&-m,k=BigInt(kk[31-Math.clz32(b)]),d=a[m^b];a[m]=r?d|d>>k|d>>(k+1n):(d|d<<k|d<<(k+1n))&up;}return a;}
 const l=table(ks.slice(0,mid),false),r=table(ks.slice(mid),true);function can(m,z){return z>=0&&z<=side&&!!(l[m&lo]&(r[m>>>mid]>>sh[z]));}
 let P=[],visits=0,cut=false,solution=null,sub=[],frames=0;const bot=new Int16Array(side),top=new Int16Array(side);
 function dfs(m){if(!m){solution=P.slice();return true;}if(++visits>cap){cut=true;return false;}
  let blocks=[],yvals=new Set;for(let a=0;a<side;){let b=a+1,f=bot[a],c=top[a];while(b<side&&bot[b]===f&&top[b]===c)b++;if(!can(m,c-f))return false;blocks.push([a,b,f,c]);if(f<c){yvals.add(f);if(c<side)yvals.add(c);}a=b;}
  for(let y of yvals){let span=0;for(let z=0;z<=blocks.length;z++){if(z<blocks.length&&blocks[z][2]<=y&&y<blocks[z][3])span+=blocks[z][1]-blocks[z][0];else if(span){if(!can(m,span))return false;span=0;}}}
  let best=null;for(let dir=0;dir<2;dir++){let floor=dir?top:bot,ceil=dir?bot:top,sgn=dir?-1:1;for(let a=0;a<side;){if(top[a]===bot[a]){a++;continue;}let y=floor[a],b=a+1;while(b<side&&top[b]>bot[b]&&floor[b]===y)b++;
   if((a===0||top[a-1]===bot[a-1]||sgn*(floor[a-1]-y)>0)&&(b===side||top[b]===bot[b]||sgn*(floor[b]-y)>0)){let ops=[];for(const right of [0,1]){const arr=[];let hh=side;for(let d=0;d<b-a;d++){let x=right?b-1-d:a+d;hh=Math.min(hh,sgn*(ceil[x]-y));arr.push(hh);}for(let rest=m;rest;rest&=rest-1){let bit=rest&-rest,k=ks[31-Math.clz32(bit)];for(let rot=0;rot<2;rot++){let w=k+rot,h=k+1-rot;if(w>b-a||h>arr[w-1]||!can(m^bit,b-a-w))continue;const x=right?b-w:a;let ok=true;for(let xx=x;xx<x+w;xx++)if((xx===x||ceil[xx]!==ceil[xx-1])&&!can(m^bit,sgn*(ceil[xx]-y)-h)){ok=false;break;}if(!ok)continue;let score=(w===b-a?8:0)+(h===arr[w-1]?6:0);ops.push([bit,k,x,dir?y-h:y,w,h,dir,score,((k*2654435761+seed*(w+1)*991)>>>0)]);}}if(!ops.length)return false;if(!best||ops.length<best.length)best=ops;ops=[];}}
   a=b;}}
  if(!best)throw Error('no support');best.sort((a,b)=>b[7]-a[7]||b[8]-a[8]);for(const [bit,k,x,y,w,h,upward] of best){let field=upward?top:bot,delta=upward?-h:h;for(let j=x;j<x+w;j++)field[j]+=delta;P.push([k,x,y,w,h]);if(dfs(m^bit))return true;P.pop();for(let j=x;j<x+w;j++)field[j]-=delta;if(cut)return false;}return false;
 }
 const ix=ks.indexOf(cornerLabel);if(ix<0)throw Error('corner');const cand=ks.map((_,i)=>i).slice(ix+1);for(let tr of cand)for(let tl of cand)for(let br of cand){if(tr===tl||tr===br||tl===br)continue;for(let v=0;v<8;v++){const ord=frames++;if(ord<firstFrame||ord>=firstFrame+numberFrames)continue;bot.fill(0);top.fill(side);let m=all;P=[];let cids=[ix,br,tl,tr],offset=[0,v&1,(v>>1)&1,(v>>2)&1],valid=true;for(let i=0;i<4;i++){let k=ks[cids[i]],w=k+offset[i],h=k+1-offset[i],x=i%2?side-w:0,y=i>=2?side-h:0;m^=1<<cids[i];P.push([k,x,y,w,h]);for(let j=x;j<x+w;j++){if(i<2){if(bot[j])valid=false;bot[j]=h;}else{if(top[j]!==side||bot[j]>y)valid=false;top[j]=y;}}}if(!valid)continue;const before=visits;let hit=dfs(m);sub.push([ord,visits-before,hit?'witness':cut?'partial':'excluded']);if(hit||cut)return {side,cornerLabel,visits,frames,sub,status:hit?'witness':'partial',solution};}}
 return {side,cornerLabel,visits,frames,sub,status:'excluded',solution};}
export { framedSquare };
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
  const [side, source, anchor, limit, seed, first, count] = process.argv.slice(2);
  const labels=[];
  for (let m=BigInt("0x"+source),k=1;m;k++,m>>=1n) if (m&1n) labels.push(k);
  console.log(JSON.stringify(framedSquare(Number(side), labels, Number(anchor), Number(limit), Number(seed||0), Number(first||0), count===undefined?Infinity:Number(count))));
}
