import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function checkAnchorBounds(rows, maps) {
  const n=13,V=Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0);
  const mass5=(a,W)=>Math.min(...a.map((v,i)=>Math.max(0,W-2*v-2*a[(i+2)%5])*Math.min(v,a[(i+2)%5])));
  function compositions(total,k,act,prefix=[]){if(k===1){act(prefix.concat(total));return}for(let j=0;j<=total;j++)compositions(total-j,k-1,act,prefix.concat(j))}
  let anchors=0,completions=0;
  for(let W=1;W<=10;W++)for(let d=0;d<=W;d++)compositions(W-d,5,c=>{
    const formula=Math.min(...c.map((v,i)=>Math.max(0,W-2*(d+v+c[(i+2)%5]))*Math.min(v,c[(i+2)%5])));
    let brute=Infinity;compositions(d,5,e=>{brute=Math.min(brute,mass5(c.map((v,i)=>v+e[i]),W));completions++});
    if(formula!==brute)throw Error('completion identity');anchors++;
  });
  const masks=Array.from({length:8192},(_,i)=>i);
  const independent=m=>V.every(i=>!(m>>i&1)||!(m&rows[i]));
  if(!rows.every((r,i)=>independent(r)&&!(r>>i&1)))throw Error('original triangle-freeness');
  const ind=masks.filter(independent),maxInd=ind.filter(m=>V.every(i=>(m>>i&1)||!independent(m|(1<<i))));
  const labels=maps.map(x=>x.labels);
  for(const l of labels){
    if(new Set(l.filter(i=>i>=0)).size!==5)throw Error('empty class');
    for(const i of V)for(const j of V)if(l[i]>=0&&l[j]>=0&&(rows[i]>>j&1)&&![1,4].includes(Math.abs(l[i]-l[j])))throw Error('homomorphism');
  }
  const halfEta16=(d,W)=>4*d<=W?8*d*(W-2*d):W*W; // numerator on denominator 16 W^2
  function bound(w,W) {
    let result=Infinity;
    for(const l of labels) {
      const c=Array(5).fill(0);let d=0;
      for(const i of V){if(l[i]<0)d+=w[i];else c[l[i]]+=w[i]}
      for(let i=0;i<5;i++){
        const x=c[i],y=c[(i+2)%5],s=x+y;
        const q=8*Math.max(0,W-2*(d+s))*Math.min(x,y);
        const e2=Math.min(2*d,Math.max(0,W-2*s));
        const eta=2*e2<=W?4*e2*(W-e2):W*W;
        if(e2===2*d&&eta!==halfEta16(d,W))throw Error('total variation scaling');
        result=Math.min(result,q+eta);
      }
    }
    return result;
  }
  function exact(w,W) {
    const sm=new Int32Array(8192),en=new Int32Array(8192);
    for(let m=1;m<8192;m++){const m0=m&(m-1),v=31-Math.clz32(m^m0);sm[m]=sm[m0]+w[v];en[m]=en[m0]+w[v]*sm[m0&rows[v]]}
    const heavy=maxInd.some(m=>2*sm[m]>=W);if(heavy)return 0;
    let best=Infinity;
    for(let m=0;m<8192;m++){const t=W-2*sm[m];if(t<0)continue;for(const i of V)if(!(m>>i&1)&&t<=2*w[i])best=Math.min(best,2*en[m]+t*sm[m&rows[i]])}
    return best*8;
  }
  let seed=626018;const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>7)%n};
  let rationalTrials=0,allPositive=0,strictLight=0,positiveExactEquality=0;
  let example=null;
  for(let k=0;k<600;k++){
    const l=labels[k%labels.length],dyes=Array.from({length:5},()=>5+rnd(40));
    const w=l.map((a,i)=>a<0?1+rnd(4):1+rnd(17)+(k%3===0?10:20)*dyes[a]);
    const W=sum(w),actual=exact(w,W),b=bound(w,W);
    if(actual>b)throw Error('original endpoint exceeds bound');
    rationalTrials++;if(w.every(z=>z>0))allPositive++;
    if(actual>0&&50*b<16*W*W){strictLight++;if(!example)example={weights:w,actualNumerator:actual,boundNumerator:b,denominator:16*W*W}}
    if(actual>0&&actual===b)positiveExactEquality++;
  }
  return {completeClassCapacityInputs:anchors,feasibleCompletions:completions,originalMaps:labels.length,
    originalRationalTrials:rationalTrials,allPositive,strictlyCertifiedLight:strictLight,positiveExactEquality,example};
}

const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const guard = read('../../../c00-sharpness/C00PrimitiveGuard.lean');
const maps = JSON.parse(read('cyclic-homomorphisms.json'));
if (createHash('sha256').update(guard).digest('hex') !== maps.graph_guard_sha256) throw Error('original graph digest');
const table = guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows = [...table.matchAll(/\| \d+ => (\d+)/g)].map(m => Number(m[1]));
console.log(JSON.stringify(checkAnchorBounds(rows, maps.maximal), null, 2));
