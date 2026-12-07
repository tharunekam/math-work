export function contactRegions(board, side) {
 const n=board.length,x=[...new Set([0,side,...board.flatMap(t=>[t[1],t[1]+t[3]])])].sort((a,b)=>a-b),y=[...new Set([0,side,...board.flatMap(t=>[t[2],t[2]+t[4]])])].sort((a,b)=>a-b);
 const cols=x.length-1,rows=y.length-1,cell=new Int16Array(cols*rows).fill(-1),xi=new Map(x.map((v,i)=>[v,i])),yi=new Map(y.map((v,i)=>[v,i]));
 const regions=board.map(b=>({area:b[3]*b[4],L:b[1],R:b[1]+b[3],B:b[2],T:b[2]+b[4]}));
 for(let i=0;i<n;i++){let [_,a,b,w,h]=board[i];for(let r=yi.get(b);r<yi.get(b+h);r++)for(let c=xi.get(a);c<xi.get(a+w);c++){let t=r*cols+c;if(cell[t]>=0)throw Error("overlap");cell[t]=i;}}
 function neighbors(k){let c=k%cols,r=Math.floor(k/cols),a=[];if(c)a.push(k-1);if(c+1<cols)a.push(k+1);if(r)a.push(k-cols);if(r+1<rows)a.push(k+cols);return a;}
 for(let t=0;t<cell.length;t++)if(cell[t]<0){
   const id=regions.length,reg={area:0,L:side,R:0,B:side,T:0},q=[t];cell[t]=id;
   for(let j=0;j<q.length;j++){const k=q[j],r=Math.floor(k/cols),c=k%cols;reg.area+=(x[c+1]-x[c])*(y[r+1]-y[r]);reg.L=Math.min(reg.L,x[c]);reg.R=Math.max(reg.R,x[c+1]);reg.B=Math.min(reg.B,y[r]);reg.T=Math.max(reg.T,y[r+1]);for(const v of neighbors(k))if(cell[v]<0){cell[v]=id;q.push(v);}}
   regions.push(reg);
 }
 const adjacency=regions.map(()=>new Set());
 for(let k=0;k<cell.length;k++)for(let v of neighbors(k))if(cell[v]!==cell[k])adjacency[cell[k]].add(cell[v]);
 return {regions,adjacency:adjacency.map(s=>[...s]),n};
}
export function releaseSolve(board,missing,side,options={}) {
 const {regions,adjacency,n}=contactRegions(board,side),labels=board.map(z=>z[0]).concat([missing]),bits=labels.map((_,i)=>1n<<BigInt(i)),areas=labels.map(k=>k*(k+1)),all=bits.slice(0,n).reduce((a,b)=>a|b,0n);
 const counts={nodes:0,activeAreaTests:0,escapes:0,physical:0,placements:0,baseCuts:0,cap:false},memo=new Set(),cache=new Map();
 const budget=options.budget??7,nodeLimit=options.nodes??100000,poseLimit=options.poseNodes??200000;
 let rootLowerBound=0;let result=null;const full=(1n<<BigInt(side))-1n;
 function freeComponents(rmask){
   const seen=new Uint8Array(regions.length),res=[];
   for(let j=n;j<regions.length;j++){if(seen[j])continue;const q=[j];seen[j]=1;let area=0,lo=side,hi=0,bot=side,top=0,boundary=0n;
    for(let a=0;a<q.length;a++){const i=q[a],z=regions[i];area+=z.area;lo=Math.min(lo,z.L);hi=Math.max(hi,z.R);bot=Math.min(bot,z.B);top=Math.max(top,z.T);for(const u of adjacency[i]){
      if(u<n&&!(bits[u]&rmask)){boundary|=bits[u];continue;}if(!seen[u]){seen[u]=1;q.push(u);}
    }}res.push({area,w:hi-lo,h:top-bot,boundary});
   }
   for(let j=0;j<n;j++)if((bits[j]&rmask)&&!seen[j]){const q=[j];seen[j]=1;let area=0,lo=side,hi=0,bot=side,top=0,boundary=0n;
     for(let t=0;t<q.length;t++){const i=q[t],z=regions[i];area+=z.area;lo=Math.min(lo,z.L);hi=Math.max(hi,z.R);bot=Math.min(bot,z.B);top=Math.max(top,z.T);
       for(const u of adjacency[i]){if(u<n&&!(bits[u]&rmask)){boundary|=bits[u];continue;}if(!seen[u]){seen[u]=1;q.push(u);}}}
     res.push({area,w:hi-lo,h:top-bot,boundary});
   }
   return res;
 }
 const memberCount=b=>{let k=0;while(b){b&=b-1n;k++}return k};
 function testArea(comp, allowed) {
   const {area,w,h}=comp;let allowedFits=0n,ss=1n,max=0;
   for(let i=0;i<labels.length;i++)if((allowed&bits[i])&&areas[i]<=area&&Math.min(w,h)>=labels[i]&&Math.max(w,h)>labels[i]){allowedFits|=bits[i];max+=areas[i];}
   if(max<area)return [false,allowedFits];const key=area+"/"+allowedFits;let ok=cache.get(key);
   if(ok===undefined){const limit=(1n<<BigInt(area+1))-1n;for(let i=0;i<labels.length;i++)if(allowedFits&bits[i])ss|=(ss<<BigInt(areas[i]))&limit;ok=!!(ss&(1n<<BigInt(area)));if(cache.size<60000)cache.set(key,ok);}
   return [ok,allowedFits];
 }
 function pack(released){
   const rows=Array(side).fill(0n),pool=[missing],fixed=[];
   for(let i=0;i<n;i++){if(released&bits[i]){pool.push(labels[i]);continue;}
     const b=board[i],z=((1n<<BigInt(b[3]))-1n)<<BigInt(b[1]);for(let y=b[2];y<b[2]+b[4];y++)rows[y]|=z;fixed.push(b);}
   let local=0,ans=null;const stack=[];
   function go(rest){
     if(++local>poseLimit){counts.cap=true;return false;}
     if(!rest.length){if(rows.some(v=>v!==full))throw Error("uncovered");ans=fixed.concat(stack.map(t=>t.slice()));return true;}
     let y=0;while(y<side&&rows[y]===full)y++;if(y===side)return false;const avail=full^rows[y],x=(avail&-avail).toString(2).length-1;
     for(let i=0;i<rest.length;i++)for(let z=0;z<2;z++){const k=rest[i],w=k+z,h=k+1-z;if(x+w>side||y+h>side)continue;
       const mask=((1n<<BigInt(w))-1n)<<BigInt(x);let fit=true;for(let r=y;r<y+h;r++)if(rows[r]&mask){fit=false;break;}if(!fit)continue;
       for(let r=y;r<y+h;r++)rows[r]|=mask;stack.push([k,x,y,w,h]);if(go(rest.filter((_,j)=>i!==j)))return true;stack.pop();for(let r=y;r<y+h;r++)rows[r]^=mask;if(local>poseLimit)return false;
     }return false;
   }go(pool);counts.placements+=local;return ans;
 }
 function visit(released,depth){
   if(result||counts.nodes>=nodeLimit){if(!result)counts.cap=true;return;}const key=released.toString(16);if(memo.has(key))return;memo.add(key);counts.nodes++;
   const free=released|bits[n],rem=all&~released,components=freeComponents(released);let branch=rem,min=n+1,haveFailure=false,cuts=[];
   for(const c of components){counts.activeAreaTests++;let [possible]=testArea(c,free);if(possible)continue;
      let [any,relevant]=testArea(c,all|bits[n]);let cut=c.boundary|(any?(relevant&rem):0n);if(!depth)counts.baseCuts++;haveFailure=true;cuts.push(cut);let size=memberCount(cut);if(size<min){min=size;branch=cut;}}
   if(!haveFailure){counts.physical++;result=pack(released);if(result)return;}
   if(depth>=budget||!branch)return;
   let used=0n,lower=0;for(const cm of cuts.sort((a,b)=>memberCount(a)-memberCount(b)))if(!(used&cm)){used|=cm;lower++;}if(!depth)rootLowerBound=lower;if(depth+lower>budget)return;
   const order=[];for(let i=0;i<n;i++)if(bits[i]&branch)order.push([i,cuts.filter(z=>!!(z&bits[i])).length]);
   order.sort((a,b)=>b[1]-a[1]);for(const [i] of order){visit(released|bits[i],depth+1);if(result)break;if(counts.nodes>=nodeLimit){counts.cap=true;break;}}
 }
 visit(0n,0);return {result,counts,rootLowerBound,holeComponents:regions.length-n};
}
