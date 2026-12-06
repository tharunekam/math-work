// Exact independent exhaustive replay. Run: node thirteen_five_pg_link.js
function replay(){
 const C=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),k-1).map(y=>[x,...y]));
 const V=Array.from({length:13},(_,i)=>i), pts=[];
 for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++)if((x||y||z)===1)pts.push([x,y,z]);
 const mask=s=>s.reduce((a,i)=>a|(1<<i),0);
 const lines=pts.map(l=>V.filter(i=>l.reduce((a,x,j)=>a+x*pts[i][j],0)%3===0));
 const triples=[...new Set(lines.flatMap(l=>C(l,3).map(mask)))].sort((a,b)=>a-b);
 const qs=C(V,5).map(mask);
 const assert=(b,m)=>{if(!b)throw Error(m)};
 assert(pts.length===13&&lines.every(l=>l.length===4)&&triples.length===52&&qs.every(q=>triples.some(t=>(t&q)===t)),"geometry");
 assert(V.every(v=>triples.filter(t=>t&(1<<v)).length===12),"regularity");
 const cap=C(V,4).map(mask).filter(q=>!triples.some(t=>(t&q)===t)), E=C(V,2);
 const capE=cap.map(q=>E.flatMap((e,i)=>(mask(e)&q)===mask(e)?[i]:[]));
 const hits=E.map((_,i)=>capE.reduce((a,l,j)=>l.includes(i)?a|(1n<<BigInt(j)):a,0n));
 const incident=V.map(v=>E.reduce((a,e,j)=>e.includes(v)?a|(1n<<BigInt(j)):a,0n));
 const bits=E.map((_,i)=>1n<<BigInt(i)), cb=cap.map((_,i)=>1n<<BigInt(i));
 const pc=x=>{let n=0;while(x){x&=x-1n;n++}return n};
 assert(cap.length===234&&hits.every(x=>pc(x)===18),"cap counts");
 let nodes=0,maxdepth=0,solutions=0;
 const all=(1n<<BigInt(cap.length))-1n, allE=(1n<<BigInt(E.length))-1n;
 function search(b,av,rem,d,depth){
  nodes++;maxdepth=Math.max(maxdepth,depth);
  if(!b)return true;if(!rem)return false;
  let best=null,gain=-1;const gs=E.map((_,i)=>(av&bits[i])?pc(b&hits[i]):0);
  if(gs.slice().sort((a,b)=>b-a).slice(0,rem).reduce((a,b)=>a+b,0)<pc(b))return false;
  for(let q=0;q<cap.length;q++)if(b&cb[q]){
   const opts=capE[q].filter(i=>av&bits[i]),g=opts.reduce((a,i)=>a+gs[i],0);
   if(!opts.length)return false;
   if(best===null||opts.length<best.length||(opts.length===best.length&&g>gain)){best=opts;gain=g;}
  }
  best.sort((a,b)=>gs[b]-gs[a]||a-b);
  for(const i of best){
   av&=~bits[i];const [u,v]=E[i];assert(d[u]<3&&d[v]<3,"degree");
   d[u]++;d[v]++;let next=av;if(d[u]===3)next&=~incident[u];if(d[v]===3)next&=~incident[v];
   const ok=search(b&~hits[i],next,rem-1,d,depth+1);d[u]--;d[v]--;if(ok)return true;
  }
  return false;
 }
 const stars=[[],...C(V.slice(1),1),...C(V.slice(1),2)];
 for(const star of stars){
  const d=V.map(()=>0);let b=all,av=allE&~incident[0];
  for(const v of star){const i=E.findIndex(e=>e[0]===0&&e[1]===v);b&=~hits[i];d[0]++;d[v]++;}
  if(search(b,av,15-star.length,d,0))solutions++;
 }
 assert(solutions===0,"extension found");
 return {points:pts.length,lines:lines.length,triples:triples.length,quintuple_checks:qs.length,cap4:cap.length,stars:stars.length,nodes,maxdepth,solutions};
}
console.log(JSON.stringify(replay()));
