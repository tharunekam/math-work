const experiment = function experiment(){
 const mod=(x,p)=>(x%p+p)%p, norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2, gcd=(a,b)=>b?gcd(b,a%b):a;
 let seed=123456789; const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
 const all=[];
 for(const blocks of [[[5,13],[41,53]],[[5,17,29],[73,89]],[[13,17,37],[97,109,137]]])for(const n of [8,16,32,64]){
  const R=Math.ceil(6*Math.sqrt(n)),pts=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)pts.push([x,y]);
  const slots=blocks.map(bl=>bl.flatMap(p=>{let s=1;while(s*s%p!==p-1)s++;return [[p,s],[p,-s]]}));
  const residues=pts.map(([x,y])=>slots.map(bl=>bl.map(([p,s])=>mod(x+s*y,p))));
  const covered=(i,j)=>i!==j&&slots.every((bl,k)=>bl.some((_,s)=>residues[i][k][s]===residues[j][k][s]));
  const hist=(A,B)=>{const h=new Map;for(const a of A)for(const b of B){let d=norm(pts[a],pts[b]);h.set(d,(h.get(d)||0)+1)}return [...h].sort((a,b)=>a[0]-b[0])};
  const isect=(A,k)=>slots[k].map((_,s)=>new Set(A.map(a=>residues[a][k][s])).size);
  let wins=[],maxA=0;
  for(let trial=0;trial<12;trial++){
   let A=[],pool=Array.from({length:pts.length},(_,i)=>i);
   let anchor=Math.floor(rnd()*pts.length);A.push(anchor);pool=pool.filter(b=>covered(anchor,b));
   while(A.length<n){
    let best=null;const tries= trial%3===0?120:64;
    for(let it=0;it<tries;it++){
     let a=Math.floor(rnd()*pts.length);if(A.includes(a))continue;
     let q=pool.filter(b=>covered(a,b));if(q.length<n)continue;
     let diversity=slots.reduce((t,_,k)=>t+isect([...A,a],k).filter(v=>v>1).length,0);
     let score=q.length*(1+0.07*(trial%3)*diversity)+(rnd()*0.01);
     if(!best||score>best.score)best={a,q,score};
    }
    if(!best)break;A.push(best.a);pool=best.q;
   }
   maxA=Math.max(maxA,A.length);if(A.length!==n)continue;
   let B=[],pal=new Set;const ordered=pool.slice().sort((i,j)=>norm(pts[i],[0,0])-norm(pts[j],[0,0]));
   while(B.length<n){
    let best=null;for(const b of ordered){if(B.includes(b))continue;const ds=new Set(A.map(a=>norm(pts[a],pts[b])));let add=[...ds].filter(d=>!pal.has(d)).length;let score=add+norm(pts[b],[0,0])*1e-7;if(!best||score<best.score)best={b,ds,score}}
    B.push(best.b);for(const d of best.ds)pal.add(d);
   }
   let h=hist(A,B),g=h.reduce((t,[d])=>gcd(t,d),0);
   wins.push({trial,A:A.map(a=>pts[a]),B:B.map(b=>pts[b]),palette:h,gcd:g,commonPool:pool.length,distinctResidueCounts:slots.map((_,k)=>isect(A,k))});
  }
  wins.sort((a,b)=>a.palette.length-b.palette.length);
  all.push({blocks,n,R,pointCount:pts.length,maxA,successes:wins.length,best:wins[0]||null,bestPrimitive:wins.find(x=>x.gcd===1)||null});
 }
 return all;
};
const audit = function audit(all){
 const mod=(x,p)=>(x%p+p)%p;
 let checked=0,pairs=0,physical=0;const summary=[];
 for(const sc of all){for(const w of [sc.best,sc.bestPrimitive].filter(Boolean)){
  const {A,B}=w;const h=new Map;const keys=new Set([...A,...B].map(a=>a.join(",")));if(keys.size!==2*sc.n)throw Error("not disjoint");for(const [x,y] of [...A,...B])if(x*x+y*y>sc.R**2)throw Error("outside disk");
  for(const a of A)for(const b of B){let x=BigInt(a[0]),y=BigInt(a[1]),u=BigInt(b[0]),v=BigInt(b[1]);let d=Number(x*x+y*y+u*u+v*v-2n*(x*u+y*v));if(!sc.blocks.every(bl=>bl.some(p=>d%p===0)))throw Error("coverage");h.set(d,(h.get(d)||0)+1);pairs++}
  let hh=[...h].sort((a,b)=>a[0]-b[0]);if(JSON.stringify(hh)!==JSON.stringify(w.palette))throw Error("histogram");let g=0;for(const [d] of hh){let a=g,b=d;while(b){[a,b]=[b,a%b]}g=a}if(g!==w.gcd)throw Error("gcd");
  let pool=0;for(let x=-sc.R;x<=sc.R;x++)for(let y=-sc.R;y<=sc.R;y++)if(x*x+y*y<=sc.R**2){physical++;if(A.every(a=>{let d=(x-a[0])**2+(y-a[1])**2;return d!==0&&sc.blocks.every(bl=>bl.some(p=>d%p===0))}))pool++}
  if(pool!==w.commonPool)throw Error("pool");checked++;
 }summary.push({n:sc.n,blocks:sc.blocks,successes:sc.successes,maxA:sc.maxA,palette:sc.best?.palette.length??null,gcd:sc.best?.gcd??null,primitivePalette:sc.bestPrimitive?.palette.length??null,pool:sc.best?.commonPool??null})}
 return {checked,pairs,physical,summary};
};
const results=experiment(); const review=audit(results); console.log(JSON.stringify({results,review},null,2));
