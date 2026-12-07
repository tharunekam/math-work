import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function squareRoot(n) {
  if(n<0n)throw Error('negative square root');
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}
}
function modPow(a,k,p) {
  let y=1n; a=(a%p+p)%p;
  for(;k;k>>=1n,a=a*a%p)if(k&1n)y=y*a%p;
  return y;
}
function localClass(a,p) {
  if(!a)throw Error('zero class');
  let v=0;while(a%p===0n){a/=p;v^=1;}
  if(p===2n){const k=Number((a%8n+8n)%8n);return v|([3,7].includes(k)?2:0)|([3,5].includes(k)?4:0);}
  return v|(modPow(a,(p-1n)/2n,p)===1n?0:2);
}
function span(values) {const group=new Set([0]);for(const v of values)for(const y of [...group])group.add(v^y);return group;}
function parity(a) {let v=0;while(a){v^=1;a&=a-1;}return v;}
function reduceRows(rows) {
  const pivots=new Map();
  for(let x of rows){while(x){const i=x.toString(2).length-1;const y=pivots.get(i);if(!y){pivots.set(i,x);break;} x^=y;}}
  return [...pivots.entries()].sort((a,b)=>b[0]-a[0]).map(a=>a[1]);
}
function coordinates(n,d,roots) {
  const values=roots.map(e=>n-e*d*d);
  const i=values.indexOf(0n);
  if(i>=0)values[i]=values.filter(x=>x).reduce((a,b)=>a*b,1n);
  return values;
}
function globalClass(n,d,roots,labels) {
  function mask(z) {
    let a=z<0n?-z:z, m=z<0n?1n:0n;
    for(let i=1;i<labels.length;i++){let p=labels[i];while(a%p===0n){a/=p;m^=1n<<BigInt(i);}}
    if(squareRoot(a)**2n!==a)throw Error('Unexpected global square factor '+a);
    return m;
  }
  const [a,b]=coordinates(n,d,roots);
  return mask(a)|(mask(b)<<BigInt(labels.length));
}
function selmer(cfg) {
  const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],primes=cfg.primes.map(BigInt),labels=[-1n,...primes];
  const n=labels.length, rows=[1n], local=[];

  for(const p of primes) {
    const bits=p===2n?3:2,size=p===2n?8:4;
    let image=new Set([0]);const witnesses=[];
    function tryAbscissa(a,d) {
      const xs=coordinates(a,d,roots).map(x=>localClass(x,p));
      if((xs[0]^xs[1]^xs[2])!==0)return;
      const pair=xs[0]|(xs[1]<<bits);
      if(!image.has(pair)){image=span([...image,pair]);witnesses.push([String(a),String(d),pair]);}
    }
    for(const r of roots)tryAbscissa(r,1n);
    for(let h=0,pk=1n;h<=24&&image.size<size;h++,pk*=p)
      for(let j=1;j<=64&&image.size<size;j++)
        for(const r of roots){tryAbscissa(r+pk*BigInt(j),1n);tryAbscissa(r-pk*BigInt(j),1n);}
    if(p===2n&&image.size<size)for(let a=-127;a<=127;a+=2)tryAbscissa(BigInt(a),2n);
    if(image.size!==size)throw Error('Unresolved local image at '+p);
    const labelsLocal=labels.map(x=>localClass(x,p));
    const columns=[...labelsLocal,...labelsLocal.map(x=>x<<bits)];
    for(let dual=1;dual<1<<(2*bits);dual++) {
      if([...image].some(y=>parity(dual&y)))continue;
      const row=columns.reduce((sum,c,j)=>sum|(BigInt(parity(c&dual))<<BigInt(j)),0n);
      if(row)rows.push(row);
    }
    local.push({p:String(p),witnesses,image:[...image].sort((a,b)=>a-b)});
  }
  const independent=reduceRows(rows);
  return {rankBound:2*n-independent.length-2,local,independent};
}

function computeRankBounds(models,descent) {
 function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
 function factor(n){
  const out=[];
  for(let p=2;p*p<=n;p+=p===2?1:2){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++;}out.push([p,e]);}
  if(n>1)out.push([n,1]);return out;
 }
 const rows=[];
 for(const model of models){
  const [a,b,c]=model.abc.map(Number),rawP=c*(b-a),rawQ=b*(c-a),s=factor(gcd(rawP,rawQ)).reduce((v,[p,e])=>v*p**Math.floor(e/2),1);
  const p=rawP/(s*s),q=rawQ/(s*s),primes=[...new Set([2,...[p,q,q-p].flatMap(n=>factor(n).map(([p])=>p))])].sort((a,b)=>a-b);
  if(!Number.isSafeInteger(q)||q>=1e12)throw Error('root range');
  const cfg={abc:model.abc,p,q,primes},local=descent.selmer(cfg);
  const roots=[0n,BigInt(p),BigInt(q)],labels=[-1n,...primes.map(BigInt)],[A,B,C]=model.abc.map(BigInt),S=BigInt(s);
  const points=[];
  for(const x of ['0',...model.marks].map(BigInt)){
   const f=(1n+A*x)*(1n+B*x)*(1n+C*x),y=descent.squareRoot(f);
   if(y*y!==f)throw Error('source input');
   const N=B*C*(1n+A*x),V=A*B*C*y;
   let u=N,v=S*S;while(v){const rem=u%v;u=v;v=rem;}
   const g=descent.squareRoot(u);
   if(g*g!==u||V%(u*g))throw Error('weighted model');
   points.push([N/u,V/(u*g),S/g]);
  }
  const global=new Set([0n]);
  function insert(mask){const old=global.size;for(const k of [...global])global.add(k^mask);return global.size!==old;}
  for(const root of roots.slice(0,2))insert(descent.globalClass(root,1n,roots,labels));
  let dimension=Math.log2(global.size),gens=[];
  for(const P of points){
   if(insert(descent.globalClass(P[0],P[2],roots,labels))){gens.push(P.map(String));dimension++;}
  }
  const rankLower=dimension-2,rankUpper=local.rankBound;
  if(rankLower>rankUpper)throw Error('rank interval');
  rows.push({abc:model.abc,marks:model.marks,scale:s,p,q,primes,gens,sourcePoints:points.map(P=>P.map(String)),rankLower,rankUpper});
 }
 return rows;
}
const packet=JSON.parse(readFileSync(new URL('census.json',import.meta.url),'utf8'));
const certificate=JSON.parse(readFileSync(new URL('rank-bounds.json',import.meta.url),'utf8'));
const models=new Map();
for(const row of packet.cases) for(const model of row.outputs) models.set(model.abc.join('/'),model);
const computed=computeRankBounds([...models.values()],{selmer,globalClass,squareRoot});
const canonical=rows=>rows.map(row=>[row.abc.join('/'),row.rankLower,row.rankUpper]).sort((a,b)=>a[0].localeCompare(b[0]));
assert.deepEqual(canonical(computed),canonical(certificate.rows));
const distribution={};
for(const row of computed) distribution[row.rankUpper]=(distribution[row.rankUpper]||0)+1;
assert.deepEqual(distribution,certificate.upperBoundDistribution);
assert.deepEqual(computed.filter(row=>row.rankUpper===8).map(row=>row.abc).sort(),certificate.rankEightModels.slice().sort());
console.log(JSON.stringify({models:computed.length,selmerUpperBounds:distribution,rankEightModels:certificate.rankEightModels}));
