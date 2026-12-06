// Unrestricted projective-plane cap transversal certificate search.
function globalReplay(){
 const C=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),k-1).map(y=>[x,...y]));
 const V=Array.from({length:13},(_,i)=>i),pts=[];
 for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++)if((x||y||z)===1)pts.push([x,y,z]);
 const mask=s=>s.reduce((a,i)=>a|(1<<i),0);
 const triples=[...new Set(pts.flatMap(l=>C(V.filter(i=>l.reduce((a,x,j)=>a+x*pts[i][j],0)%3===0),3).map(mask)))];
 const cap=C(V,4).map(mask).filter(q=>!triples.some(t=>(q&t)===t)),E=C(V,2);
 const rows=cap.map(q=>E.flatMap((e,i)=>(mask(e)&q)===mask(e)?[i]:[]));
 const hits=E.map((_,i)=>rows.reduce((a,l,j)=>l.includes(i)?a|(1n<<BigInt(j)):a,0n));
 const eb=E.map((_,i)=>1n<<BigInt(i)),cb=cap.map((_,i)=>1n<<BigInt(i));
 const pc=x=>{let n=0;while(x){x&=x-1n;n++}return n};
 if(triples.length!==52||cap.length!==234||!hits.every(x=>pc(x)===18))throw Error("geometry");
 let nodes=0,depthmax=0;
 function go(b,av,rem,depth){
  nodes++;depthmax=Math.max(depthmax,depth);
  if(!b)return true;if(!rem)return false;
  const gs=E.map((_,i)=>(av&eb[i])?pc(b&hits[i]):0);
  // The sum of the largest rem gains upper-bounds union coverage even if gains overlap.
  if(gs.slice().sort((a,b)=>b-a).slice(0,rem).reduce((a,b)=>a+b,0)<pc(b))return false;
  let best=null,bg=-1;
  for(let q=0;q<cap.length;q++)if(b&cb[q]){
   const opts=rows[q].filter(i=>av&eb[i]),g=opts.reduce((a,i)=>a+gs[i],0);
   if(!opts.length)return false;
   if(best===null||opts.length<best.length||(opts.length===best.length&&g>bg)){best=opts;bg=g;}
  }
  best.sort((a,b)=>gs[b]-gs[a]||a-b);
  // A feasible completion has a first selected edge of this row in this order.
  // Forbid that edge from later branches. No restrictions on degrees or star.
  for(const i of best){av&=~eb[i];if(go(b&~hits[i],av,rem-1,depth+1))return true;}
  return false;
 }
 const ok=go((1n<<BigInt(cap.length))-1n,(1n<<BigInt(E.length))-1n,15,0);
 if(ok)throw Error("15-edge transversal exists");
 return {triples:triples.length,cap4:cap.length,pairs:E.length,degree_restrictions:false,star_restrictions:false,budget:15,nodes,depthmax,feasible:ok};
}
console.log(JSON.stringify(globalReplay()));
