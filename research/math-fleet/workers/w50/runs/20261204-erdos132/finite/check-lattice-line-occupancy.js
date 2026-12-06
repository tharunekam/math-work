// Exhaustive integer arithmetic. Index (x,y) by 4*x+y.
function gcd(a,b) { return b ? gcd(b,a%b) : a; }
function run() {
  const site = Array.from({length:16},(_,i)=>[i>>2,i%4]);
  const slopes = [];
  const direction = site.map(([a,b])=>site.map(([c,d])=>{
    let x=a-c,y=b-d;
    if (x===0 && y===0) return -1;
    if (x<0 || (x===0&&y<0)) {x=-x;y=-y;}
    const g=gcd(Math.abs(x),Math.abs(y)); x/=g; y/=g;
    const q=slopes.findIndex(t=>t[0]===x&&t[1]===y);
    return q<0 ? slopes.push([x,y])-1 : q;
  }));
  const intercept = slopes.map(([x,y])=>site.map(([a,b])=>x===0?a:x*b-y*a));
  const tests={subsets:0,nonempty:0,anchoredCaps:0,noThreeAtAnchor:0,offLineRichLines:0,
    sharpAnchoredSigned:0,sharpFoldedNoThree:0,sharpRichSigned:0};
  for(let mask=0;mask<(1<<16);++mask){
    ++tests.subsets;
    const A=site.map((_,i)=>i).filter(i=>mask&(1<<i));
    if(A.length===0)continue;
    ++tests.nonempty;
    const dirs=new Set();
    for(const i of A)for(const j of A)if(i!==j)dirs.add(direction[i][j]);
    const folds=new Set(Array.from(dirs,k=>slopes[k][0]+'/'+Math.abs(slopes[k][1])));
    for(const p of A) {
      let L=1;
      for(const k of dirs){
        const target=intercept[k][p];
        const line=A.filter(q=>intercept[k][q]===target);
        L=Math.max(L,line.length);
      }
      if(A.length-1>dirs.size*(L-1)||A.length-1>2*folds.size*(L-1))throw Error('caps '+mask);
      ++tests.anchoredCaps;
      if(A.length-1===dirs.size*(L-1))++tests.sharpAnchoredSigned;
      if(L<=2) {
        if(A.length-1>2*folds.size)throw Error('no three '+mask);
        ++tests.noThreeAtAnchor;
        if(A.length-1===2*folds.size)++tests.sharpFoldedNoThree;
      }
    }
    for(const k of dirs){
      const counts=new Map();
      for(const x of A){const b=intercept[k][x];counts.set(b,1+(counts.get(b)||0));}
      for(const [b,occ] of counts)if(2<=occ&&occ<A.length){
        const off=A.find(p=>intercept[k][p]!==b);
        const visible=new Set(A.filter(x=>intercept[k][x]===b).map(x=>direction[off][x]));
        if(visible.size!==occ||visible.has(k)||occ>=dirs.size||occ>=2*folds.size)throw Error('rich '+mask);
        ++tests.offLineRichLines;
        if(occ+1===dirs.size)++tests.sharpRichSigned;
      }
    }
  }
  return tests;
}
console.log(JSON.stringify(run()));