"use strict";
function makeOracle(n) {
  if (!Number.isInteger(n) || n < 2 || n > 22) throw Error("subset dimension");
  const count = 2 ** n, rows = new Uint8Array(count), index = new Uint8Array(count);
  for (let i=0; i<n; ++i) index[1<<i]=i;
  for (let mask=1; mask<count; ++mask) rows[mask]=rows[mask&(mask-1)]+1;
  const scratch = new Float64Array(count);
  function value(f, exact=false) {
    if (f.length!==n || f[0]!==0 || new Set(f).size!==n ||
        f.some(x=>!Number.isInteger(x)||x<0||x>=n)) throw Error("illegal bands");
    const A = Array.from({length:n}, (_,i)=>Array.from({length:n},
      (_,j)=>exact?BigInt(f[Math.abs(i-j)]):f[Math.abs(i-j)]));
    const d=exact?Array(count):scratch;
    d[0]=exact?1n:1;
    for(let mask=1;mask<count;mask++) {
      const row=A[rows[mask]-1];
      let s=exact?0n:0;
      for(let b=mask;b;b&=b-1) {
        const bit=b&-b;
        s+=row[index[bit]]*d[mask^bit];
      }
      d[mask]=s;
    }
    return d[count-1];
  }
  return {value};
}
function scan(n, options={}) {
  const oracle=makeOracle(n), id=Array.from({length:n},(_,i)=>i);
  const orig=oracle.value(id,true), x=Number(orig), trials=[], exactMargin=1e-10;
  const best=[];
  let near=0, examined=0;
  const seen=new Set();
  function visit(f, description) {
    const key=f.join(",");if(seen.has(key))return;seen.add(key);
    const y=oracle.value(f);examined++;
    if (y <= x*(1+exactMargin)) {
      near++;const b=oracle.value(f,true);
      trials.push({description,bands:f.slice(),permanent:String(b),difference:String(b-orig)});
    }
    best.push({description,bands:f.slice(),ratio:y/x});
    best.sort((a,b)=>a.ratio-b.ratio);if(best.length>3)best.pop();
  }
  for(let a=1;a<n;a++)for(let b=a+1;b<n;b++) {
    const f=id.slice();[f[a],f[b]]=[f[b],f[a]];visit(f,[a,b]);
  }
  if(options.three) {
    for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(const rev of [false,true]){
      const f=id.slice();
      if(rev){f[a]=c;f[b]=a;f[c]=b;}else{f[a]=b;f[b]=c;f[c]=a;}
      visit(f,[a,b,c,rev?"reverse":"forward"]);
    }
  }
  for(const b of best) {
    const y=oracle.value(b.bands,true); b.permanent=String(y);b.difference=String(y-orig);
  }
  return {n,identity:String(orig),testedDistinct:examined,withinMargin:near,exactNear:trials,best,
    scope:options.three?"all single transpositions and three-cycles":"all single transpositions"};
}
module.exports={makeOracle,scan};
if(require.main===module)console.log(JSON.stringify(scan(Number(process.argv[2]),{three:process.argv.includes("--three")}),null,2));