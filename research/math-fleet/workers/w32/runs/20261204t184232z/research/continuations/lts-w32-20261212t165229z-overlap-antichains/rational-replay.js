// Separate rational replay, no scaled Cartesian displacement computation.
const factors=[[2n,1n],[3n,2n],[4n,1n],[5n,2n],[10n,1n],[10n,3n],[8n,7n],[11n,4n]];
const gcd=(x,y)=>y===0n?(x<0n?-x:x):gcd(y,x%y);
const N=([x,y])=>x*x+y*y;
const wt=x=>x.toString(2).replace(/0/g,"").length;
function subsets(g,r,start=0){if(r===0)return [[]];let out=[];for(let j=start;j<=g-r;j++)for(let t of subsets(g,r-1,j+1))out.push([j,...t]);return out;}
function run(){
let results=[],tested=0,diagonal=0;
for(const [g,r,k] of [[4,2,2],[5,3,4],[6,3,4],[6,4,5],[7,4,5],[8,5,6],[8,6,7]]){
 let P=factors.slice(0,g).map(N);
 for(const mode of ["cluster","spread"]){
 let words=[];
 for(let j=0;j<k;j++){
  let best=-1,score=-Infinity;
  for(let w=0;w<2**r;w++)if(!words.includes(w)){
   let s=mode==="cluster"?-wt(w):words.length?Math.min(...words.map(v=>wt(v^w))):0;
   if(s>score){score=s;best=w;}
  }words.push(best);
 }
 let points=[];
 for(const ids of subsets(g,r))for(const w of words){
  let x=1n,y=0n,Q=1n;
  for(let t=0;t<r;t++){let [a,b]=factors[ids[t]];if(w>>t&1)b=-b;[x,y]=[x*a-y*b,x*b+y*a];Q*=P[ids[t]];}
  if(x%2n===0n)[x,y]=[-y,x];if(x<0n){x=-x;y=-y;}
  if(N([x,y])!==Q)throw Error("norm");
  points.push({x,y,Q});
 }
 for(const twist of ["aligned","conjugated"]){
  let global=new Set(),pinned=0,diag=new Set();
  for(let i=0;i<points.length;i++){
   const {x,y,Q}=points[i];let local=new Set();
   for(let j=0;j<points.length;j++){
    const {x:u,y:v,Q:R}=points[j];
    // A=(x,-y)/Q. B=(v,u)/R or (-v,u)/R.
    const dot=(twist==="aligned"?x*v:-x*v)-y*u;
    const num=Q+R-2n*dot,den=Q*R,d=gcd(num,den),key=(num/d)+"/"+(den/d);
    global.add(key);local.add(key);tested++;
    if(i===j&&twist==="conjugated"){
     if(num!==2n*(x+y)*(x+y))throw Error("reflection formula");
     if(d!==1n||diag.has(key))throw Error("diagonal");diag.add(key);diagonal++;
    }
   }pinned=Math.max(pinned,local.size);
  }
  results.push({g,r,k,mode,twist,n:points.length,K:global.size,pinned,diagonal:diag.size});
 }
 }
}
return {results,tested,diagonal};
}

const expected={
  "results": [
    {
      "g": 4,
      "r": 2,
      "k": 2,
      "mode": "cluster",
      "twist": "aligned",
      "n": 12,
      "K": 82,
      "pinned": 12,
      "diagonal": 0
    },
    {
      "g": 4,
      "r": 2,
      "k": 2,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 12,
      "K": 72,
      "pinned": 12,
      "diagonal": 12
    },
    {
      "g": 4,
      "r": 2,
      "k": 2,
      "mode": "spread",
      "twist": "aligned",
      "n": 12,
      "K": 65,
      "pinned": 12,
      "diagonal": 0
    },
    {
      "g": 4,
      "r": 2,
      "k": 2,
      "mode": "spread",
      "twist": "conjugated",
      "n": 12,
      "K": 65,
      "pinned": 12,
      "diagonal": 12
    },
    {
      "g": 5,
      "r": 3,
      "k": 4,
      "mode": "cluster",
      "twist": "aligned",
      "n": 40,
      "K": 945,
      "pinned": 40,
      "diagonal": 0
    },
    {
      "g": 5,
      "r": 3,
      "k": 4,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 40,
      "K": 704,
      "pinned": 40,
      "diagonal": 40
    },
    {
      "g": 5,
      "r": 3,
      "k": 4,
      "mode": "spread",
      "twist": "aligned",
      "n": 40,
      "K": 963,
      "pinned": 40,
      "diagonal": 0
    },
    {
      "g": 5,
      "r": 3,
      "k": 4,
      "mode": "spread",
      "twist": "conjugated",
      "n": 40,
      "K": 675,
      "pinned": 40,
      "diagonal": 40
    },
    {
      "g": 6,
      "r": 3,
      "k": 4,
      "mode": "cluster",
      "twist": "aligned",
      "n": 80,
      "K": 4100,
      "pinned": 80,
      "diagonal": 0
    },
    {
      "g": 6,
      "r": 3,
      "k": 4,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 80,
      "K": 2817,
      "pinned": 80,
      "diagonal": 80
    },
    {
      "g": 6,
      "r": 3,
      "k": 4,
      "mode": "spread",
      "twist": "aligned",
      "n": 80,
      "K": 4099,
      "pinned": 80,
      "diagonal": 0
    },
    {
      "g": 6,
      "r": 3,
      "k": 4,
      "mode": "spread",
      "twist": "conjugated",
      "n": 80,
      "K": 2745,
      "pinned": 80,
      "diagonal": 80
    },
    {
      "g": 6,
      "r": 4,
      "k": 5,
      "mode": "cluster",
      "twist": "aligned",
      "n": 75,
      "K": 3675,
      "pinned": 75,
      "diagonal": 0
    },
    {
      "g": 6,
      "r": 4,
      "k": 5,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 75,
      "K": 2415,
      "pinned": 75,
      "diagonal": 75
    },
    {
      "g": 6,
      "r": 4,
      "k": 5,
      "mode": "spread",
      "twist": "aligned",
      "n": 75,
      "K": 3843,
      "pinned": 75,
      "diagonal": 0
    },
    {
      "g": 6,
      "r": 4,
      "k": 5,
      "mode": "spread",
      "twist": "conjugated",
      "n": 75,
      "K": 2512,
      "pinned": 75,
      "diagonal": 75
    },
    {
      "g": 7,
      "r": 4,
      "k": 5,
      "mode": "cluster",
      "twist": "aligned",
      "n": 175,
      "K": 21375,
      "pinned": 175,
      "diagonal": 0
    },
    {
      "g": 7,
      "r": 4,
      "k": 5,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 175,
      "K": 13575,
      "pinned": 175,
      "diagonal": 175
    },
    {
      "g": 7,
      "r": 4,
      "k": 5,
      "mode": "spread",
      "twist": "aligned",
      "n": 175,
      "K": 22245,
      "pinned": 175,
      "diagonal": 0
    },
    {
      "g": 7,
      "r": 4,
      "k": 5,
      "mode": "spread",
      "twist": "conjugated",
      "n": 175,
      "K": 13807,
      "pinned": 175,
      "diagonal": 175
    },
    {
      "g": 8,
      "r": 5,
      "k": 6,
      "mode": "cluster",
      "twist": "aligned",
      "n": 336,
      "K": 83505,
      "pinned": 336,
      "diagonal": 0
    },
    {
      "g": 8,
      "r": 5,
      "k": 6,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 336,
      "K": 49762,
      "pinned": 336,
      "diagonal": 336
    },
    {
      "g": 8,
      "r": 5,
      "k": 6,
      "mode": "spread",
      "twist": "aligned",
      "n": 336,
      "K": 86615,
      "pinned": 336,
      "diagonal": 0
    },
    {
      "g": 8,
      "r": 5,
      "k": 6,
      "mode": "spread",
      "twist": "conjugated",
      "n": 336,
      "K": 52222,
      "pinned": 336,
      "diagonal": 336
    },
    {
      "g": 8,
      "r": 6,
      "k": 7,
      "mode": "cluster",
      "twist": "aligned",
      "n": 196,
      "K": 28195,
      "pinned": 196,
      "diagonal": 0
    },
    {
      "g": 8,
      "r": 6,
      "k": 7,
      "mode": "cluster",
      "twist": "conjugated",
      "n": 196,
      "K": 16366,
      "pinned": 196,
      "diagonal": 196
    },
    {
      "g": 8,
      "r": 6,
      "k": 7,
      "mode": "spread",
      "twist": "aligned",
      "n": 196,
      "K": 27679,
      "pinned": 196,
      "diagonal": 0
    },
    {
      "g": 8,
      "r": 6,
      "k": 7,
      "mode": "spread",
      "twist": "conjugated",
      "n": 196,
      "K": 17415,
      "pinned": 196,
      "diagonal": 196
    }
  ],
  "tested": 782824,
  "diagonal": 1828
};
const actual=run();if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('replay mismatch');console.log(JSON.stringify(actual,null,2));
