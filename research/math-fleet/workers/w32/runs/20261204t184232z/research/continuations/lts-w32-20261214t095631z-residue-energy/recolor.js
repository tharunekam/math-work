function recolor(input) {
 const N=(x,y)=>x*x-x*y+y*y,D=(a,b)=>N(a[0]-b[0],a[1]-b[1]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 let rows=[];
 for(let row of input.rows){
  let {A,B,n,ps}=row,W=[...A,...B],M=W.length,colors=Array.from({length:M},(_,i)=>+(i>=n)),best=colors.slice(),dist=Array.from({length:M},(_,i)=>Int32Array.from(W.map(b=>D(W[i],b)))),max=Math.max(...W.map(z=>N(...z)))*4;
  let hist=new Int32Array(max+1),K=0;
  function upd(l,d){let old=hist[l];hist[l]+=d;if(hist[l]<0)throw Error("negative histogram");if(!old&&hist[l])K++;if(old&&!hist[l])K--;}
  for(let i=0;i<M;i++)for(let j=0;j<i;j++)if(colors[i]!==colors[j])upd(dist[i][j],1);
  if(K!==row.K)throw Error("initial palette");
  let bestK=K,accepted=0,uphill=0,improvements=0,state=(0x9e3779b9+row.si*131+row.seed*13)>>>0;
  function rng(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
  const pick=k=>Math.floor(rng()*k);
  function active(){let g=0,act=ps.map(()=>false);for(let l=1;l<hist.length;l++)if(hist[l]){g=gcd(g,l);ps.forEach((p,i)=>{if(l%p===0)act[i]=true;});}return g===1&&act.every(Boolean);}
  for(let t=0;t<12000;t++){
   let size=t%5===0?3:t%3===0?2:1,ix=[],chosen=new Set;
   for(let c=0;c<2;c++)for(let j=0;j<size;j++){let i;do{i=pick(M)}while(colors[i]!==c||chosen.has(i));chosen.add(i);ix.push(i);}
   let before=K;
   // Only edges with precisely one flipped endpoint change.
   function flip(){for(let i of ix)for(let j=0;j<M;j++)if(!chosen.has(j))upd(dist[i][j],colors[i]===colors[j]?1:-1);for(let i of ix)colors[i]^=1;}
   flip();let delta=K-before,temperature=2.4*(1-t/12000)+0.06;
   if(delta<=0||rng()<Math.exp(-delta/temperature)){
    accepted++;if(delta>0)uphill++;
    if(K<bestK&&active()){bestK=K;best=colors.slice();improvements++;}
   }else flip();
  }
  let a=W.filter((_,i)=>best[i]===0),b=W.filter((_,i)=>best[i]===1),pal=[...new Set(a.flatMap(x=>b.map(y=>D(x,y))))].sort((a,b)=>a-b);
  if(a.length!==n||b.length!==n||pal.length!==bestK||pal.reduce(gcd,0)!==1||ps.some(p=>!pal.some(l=>l%p===0)))throw Error("final validation");
  rows.push({...row,A:a,B:b,palette:pal,K:bestK,previousK:row.K,accepted,uphill,improvements});
 }
 return {proposals_per_row:12000,rows};
}
const fs=require('fs');console.log(JSON.stringify(recolor(JSON.parse(fs.readFileSync(process.argv[2],'utf8')))));
