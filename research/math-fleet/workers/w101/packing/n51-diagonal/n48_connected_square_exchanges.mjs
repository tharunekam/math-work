// Enumerate alternative exact tilings of connected patches in a known 140-square.
// Coordinates are [label,x,y,width,height]. A node limit affects search coverage only.
import {readFileSync} from 'node:fs';

function enumerateHole(removed,available,limit,accept){
 const minX=Math.min(...removed.map(r=>r[1])), minY=Math.min(...removed.map(r=>r[2]));
 const w=Math.max(...removed.map(r=>r[1]+r[3]))-minX,h=Math.max(...removed.map(r=>r[2]+r[4]))-minY;
 const side=Math.max(w,h),area=removed.reduce((a,r)=>a+r[3]*r[4],0), full=(1n<<BigInt(side))-1n;
 const rows=Array(side).fill(0n),cols=Array(side).fill(0n),small=[0n];
 for(let i=1;i<=side+1;i++)small.push((small[i-1]<<1n)|1n);
 const known=new Map(),widthCache=new Map(),areaCache=new Map();let nodes=0,cut=0,cornerCut=0,capped=false;const answer=[];
 function flip(x,y,w,h){const X=small[w]<<BigInt(x),Y=small[h]<<BigInt(y);for(let j=y;j<y+h;j++)rows[j]^=X;for(let i=x;i<x+w;i++)cols[i]^=Y;}
 for(const [k,x,y,w,h] of removed)flip(x-minX,y-minY,w,h);
 const values = Array.from({length:49}, (_,k)=>k*(k+1));
 const allowedByArea=Array.from({length:area+1},(_,a)=>small[Math.min(side,48,Math.floor((Math.sqrt(1+4*a)-1)/2))]);
 const areaMask=(2n<<BigInt(area))-1n;
 function areaReachable(m,needed){if(needed>6000)return true;let v=areaCache.get(m);if(!v){v=1n;for(let q=m;q;q&=q-1n){let k=bitIndex(q&-q)+1;v|=(v<<BigInt(values[k]))&areaMask;}areaCache.set(m,v);}return Boolean((v>>BigInt(needed))&1n);}
 const bitIndex=x=>x.toString(2).length-1;
 function lengths(v){let z=known.get(v);if(z)return z;z=[];let b=v;while(b){
   const f=b&-b,r=(((b^(b+f))>>1n)&(-f));z.push([bitIndex(f),bitIndex(r)+1]);b^=r;
 }known.set(v,z);return z}
 function lenChoices(m){let p=widthCache.get(m);if(p)return p;p=1n;for(let v=m;v;v&=v-1n){let k=BigInt(bitIndex(v&-v)+1);p|=(p<<k)|(p<<(k+1n));p&=(full<<1n)|1n;}widthCache.set(m,p);return p}
 function segments(v,x,dir){for(const [l,r] of lengths(v))if(l<=x&&x<r)return dir>0?r-x:x-l+1;return 0}
 function dfs(m,area){
  if(++nodes>limit){capped=true;return false}if(area===0){
    if(!rows.every(v=>!v))throw Error("remaining cell after area zero");
    const placed=answer.map(([k,x,y,w,h])=>[k,x+minX,y+minY,w,h]); accept(placed); return false;
  }
  m &= allowedByArea[area];
  if(!m||!areaReachable(m,area))return false;
  const poss=lenChoices(m),banned=new Set();
  for(const a of [rows,cols]){
   let prev=-1n;for(const r of a){if(!r||r===prev)continue;prev=r;if(banned.has(r))continue;banned.add(r);
    for(const [l,t] of lengths(r))if(!(poss&(1n<<BigInt(t-l)))){cut++;return false;}}
  }
  const max=bitIndex(m)+1;
  let best=null,nops=1e20;
  const count=v=>{let n=0;while(v){v&=v-1n;n++;}return n};
  const bands=[];for(let y=0;y<side;){let t=y+1;while(t<side&&rows[t]===rows[y])t++;bands.push([y,t,rows[y]]);y=t}
  for(let bi=0;bi<bands.length;bi++){const [l,t,mask]=bands[bi];if(!mask)continue;
   for(const dy of [1,-1]){const y=dy>0?l:t-1,n=y-dy;
    const before=n<0||n>=side?0n:rows[n];for(const [a,b] of lengths(mask))for(const dx of [1,-1]){
     const x=dx>0?a:b-1;if(before&(1n<<BigInt(x)))continue;
     let width=side,short=0,long=0;for(let j=bi;j>=0&&j<bands.length;j+=dy){
      const [bot,top,at]=bands[j];width=Math.min(width,segments(at,x,dx));if(!width)break;
      const depth=dy>0?top-y:y-bot+1;short=Math.max(short,Math.min(width,depth-1));long=Math.max(long,Math.min(width-1,depth));
      if(depth>=max+1)break;
     }
     const u=m&small[short],v=m&small[long],n=count(u)+count(v);
     if(!n){cornerCut++;return false}if(n<nops){nops=n;best=[x,y,dx,dy,u,v];}
    }
   }
  }
  if(!best)return false;
  const [x,y,dx,dy,u,v]=best;
  for(let line=u|v;line;){let k=bitIndex(line)+1,bit=1n<<BigInt(k-1);line^=bit;
   for(let o=0;o<2;o++){if(!((o?v:u)&bit))continue;let w=k+o,h=k+1-o,l=dx>0?x:x-w+1,b=dy>0?y:y-h+1;
    flip(l,b,w,h);answer.push([k,l,b,w,h]);dfs(m^bit,area-k*(k+1));answer.pop();flip(l,b,w,h);if(capped)return false;
   }
  }return false;
 }
 dfs(available,area);return {nodes,cut,cornerCut,capped};
}

function discoverExchanges(hex,tiles,known,enumerate,maxPieces,minPieces,nodeCap,shard=0,factor=1){
 const bits=k=>1n<<BigInt(k-1), inv=tiles.reduce((m,p)=>m|bits(p[0]),0n),all=(1n<<48n)-1n;
 const connected=(a,b)=>((a[1]+a[3]===b[1]||b[1]+b[3]===a[1])&&Math.max(a[2],b[2])<Math.min(a[2]+a[4],b[2]+b[4]))||((a[2]+a[4]===b[2]||b[2]+b[4]===a[2])&&Math.max(a[1],b[1])<Math.min(a[1]+a[3],b[1]+b[3]));
 const graph=tiles.map(a=>tiles.map(b=>connected(a,b)));
 const queue=tiles.map((r,i)=>[1<<i,[i]]),had=new Set(queue.map(b=>b[0]));const result=[],stats={n:0,nodes:0,capped:0,completions:0};
 for(let at=0;at<queue.length;at++){const [M,S]=queue[at];
  if(S.length<maxPieces)for(let i=0;i<tiles.length;i++){const v=1<<i;if((M&v)||had.has(M|v)||!S.some(j=>graph[j][i]))continue;had.add(M|v);queue.push([M|v,[...S,i]]);}
  if(S.length<minPieces||at%factor!==shard)continue;
  const patch=S.map(i=>tiles[i]);const locked=inv^patch.reduce((m,r)=>m|bits(r[0]),0n);
  const z=enumerate(patch,all^locked,nodeCap,p=>{stats.completions++;const m=locked|p.reduce((m,r)=>m|bits(r[0]),0n),key=m.toString(16);if(known.has(key))return;known.add(key);const geometry=tiles.filter((_,i)=>!(M&(1<<i))).concat(p);result.push({mask:key,base:hex,removed:patch.map(r=>r[0]),added:p,geometry});});stats.n++;stats.nodes+=z.nodes;stats.capped+=+z.capped;
 }return {stats,result};
}

function verify(rows){const cells=new Uint8Array(19600);let mask=0n;for(const [k,x,y,w,h] of rows){if(!(0<x+1&&0<y+1&&0<w&&0<h&&x+w<=140&&y+h<=140&&Math.min(w,h)===k&&Math.max(w,h)===k+1))throw Error("bounds");const b=1n<<BigInt(k-1);if(mask&b)throw Error("duplicate");mask|=b;for(let a=x;a<x+w;a++)for(let b=y;b<y+h;b++)if(++cells[140*b+a]!==1)throw Error("overlap");}if(cells.some(v=>v!==1))throw Error("hole");return mask.toString(16)}

export {enumerateHole, discoverExchanges, verify};
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const [input, maximum, limit, shard='0', factor='1'] = process.argv.slice(2);
 const boards = JSON.parse(readFileSync(input, 'utf8'));
 const known = new Set(Object.keys(boards));
 for (const [mask, rows] of Object.entries(boards)) {
  if (verify(rows) !== mask) throw Error('bad source mask');
  const {stats, result} = discoverExchanges(mask, rows, known, enumerateHole, Number(maximum), 1, Number(limit), Number(shard), Number(factor));
  for (const r of result) if (verify(r.geometry) !== r.mask) throw Error('bad result');
  console.log(JSON.stringify({mask,stats,result}));
 }
}
