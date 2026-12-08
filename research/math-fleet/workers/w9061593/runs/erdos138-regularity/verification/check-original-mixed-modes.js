'use strict';

function checkOriginalModes(configs) {
  const stats = { fixtures:0, directions:0, fibers:0, goodOrigins:0, lineComparisons:0,
    multipleModes:0, thresholdsAboveOne:0, selectedHeights:0, verticalRelations:0 };
  let totalQuadruples = 0n;
  let testedThinBudgets=0, nonemptyThinUnions=0, mixedThinAndHeavy=0;
  const fail = msg => { throw Error(msg); };
  for (const {p, m, blocks, sample, thin} of configs) {
    const mod = x => (x % p + p) % p;
    const count = p**m, weights = Array.from({length:m}, (_,i)=>p**i);
    const xs = Array.from({length:count}, (_,a)=>weights.map(w=>Math.floor(a/w)%p));
    const encode = x => x.reduce((v,k,i)=>v+k*weights[i],0);
    const component = x => {
      if (!blocks) return 0;
      const a = x[0] < Math.ceil(p/2), b = x[1] < Math.ceil(p/2);
      return a===b ? (a ? 0 : 1) : -1;
    };
    const domain = (x,z) => component(x)>=0 && (!thin ||
      mod(x.reduce((s,v,i)=>s+(i+1)*v,iSeed)+3*z+2*component(x)) !== 0);
    const iSeed = 11;
    const value = (x,z) => {
      const k = component(x);
      return mod((k+1)*(2*z+k+3)*x.reduce((a,b)=>mod(a*b),1)
        + (k+5)*x.reduce((a,b)=>a+b,0) + 4*z + k);
    };
    let fixtureNonconstant = false;
    for (let d = 0; d<sample; d++) {
      const h = Array.from({length:m},(_,i)=>1+(d*(2*i+1)+i)%(p-1));
      const vertices = xs.map(x=>Array.from({length:1<<m},(_,mask)=>encode(
        x.map((v,i)=>mod(v+((mask>>i&1)?h[i]:0))))));
      const sign = Array.from({length:1<<m},(_,mask)=>{
        let n=0; for(let j=0;j<m;j++) n += mask>>j&1;
        return (m-n)%2===0 ? 1 : -1;
      });
      const modeFibers = [], validHeights = [];
      for(let z=0;z<p;z++) {
        const groups = new Map(), lineTags = Array.from({length:m},()=>new Map());
        let n=0;
        for(let a=0;a<count;a++) {
          const v=vertices[a];
          if (!v.every(k=>domain(xs[k],z))) continue;
          const mark=mod(v.reduce((s,k,j)=>s+sign[j]*value(xs[k],z),0));
          n++;
          for(let i=0;i<m;i++) {
            const label=a-xs[a][i]*weights[i], prev=lineTags[i].get(label);
            if(prev!==undefined) {
              if(prev!==mark) fail('mixed mark varied on an occupied original line');
              stats.lineComparisons++;
            } else lineTags[i].set(label,mark);
          }
          if(!groups.has(mark)) groups.set(mark,[]);
          groups.get(mark).push(a);
        }
        if(n===0) continue;
        for(let threshold=1;threshold<=p;threshold++) {
          const removed=[...groups.values()].filter(xs=>xs.length<threshold**m).reduce((k,xs)=>k+xs.length,0);
          if(removed>m*p**(m-1)*(threshold-1)) fail('all subthreshold atoms exceeded common line budget');
          testedThinBudgets++;
          if(removed>0)nonemptyThinUnions++;
          if(removed>0 && removed<n)mixedThinAndHeavy++;
        }
        const t=Math.ceil(n/(2*m*p**(m-1)));
        const [tag, origins]=Array.from(groups).sort((a,b)=>b[1].length-a[1].length)[0];
        if(origins.length<t**m) fail('genuine atom too small');
        stats.fibers++; stats.goodOrigins+=n;
        if(groups.size>1){stats.multipleModes++;fixtureNonconstant=true;}
        if(t>1)stats.thresholdsAboveOne++;
        validHeights.push(z); modeFibers.push({z,tag,origins,t, hist:[...groups].map(([v,us])=>[v,BigInt(us.length)])});
      }
      if(validHeights.length===0) continue;
      const membership = Array.from({length:count},()=>[]);
      for(const row of modeFibers)
        for(const a of row.origins) membership[a].push([row.z,row.tag]);
      const selected=membership.reduce((a,b)=>b.length>a.length?b:a,[]);
      const r=Math.min(...modeFibers.map(row=>row.t**m));
      if(selected.length*count<r*validHeights.length) fail('fixed physical origin count');
      const vertical=new Map();
      for(const [a,fa] of selected) for(const [b,fb] of selected) {
        const s=mod(a+b), out=mod(fa+fb);
        if(vertical.has(s)){
          if(vertical.get(s)!==out) fail('vertical Freiman relation');
          stats.verticalRelations++;
        } else vertical.set(s,out);
      }
      const buckets = new Map();
      for (const u of modeFibers) for (const v of modeFibers)
        for (const [k,n] of u.hist) for (const [l,q] of v.hist) {
          const id=mod(u.z+v.z)*p+mod(k+l);
          buckets.set(id,(buckets.get(id)||0n)+n*q);
        }
      let quads=0n;
      for (const v of buckets.values()) quads+=v*v;
      const leastFiber=Math.min(...selected.map(([z])=>modeFibers.find(r=>r.z===z).origins.length));
      if(BigInt(p)*quads<BigInt(selected.length)**4n*BigInt(leastFiber)**4n)
        fail('true independently resampled physical quadruple energy too small');
      totalQuadruples+=quads;
      stats.selectedHeights+=selected.length;stats.directions++;
    }
    if(blocks && !thin && m===2 && !fixtureNonconstant) fail('fixture missed distinct genuine modes');
    stats.fixtures++;
  }
  return {...stats,testedThinBudgets,nonemptyThinUnions,mixedThinAndHeavy,independentlyBalancedQuadruples:totalQuadruples.toString()};
}

const configs=[
  {p:5,m:2,blocks:false,thin:false,sample:4},
  {p:7,m:3,blocks:false,thin:true,sample:5},
  {p:5,m:4,blocks:false,thin:true,sample:3},
  {p:11,m:2,blocks:true,thin:false,sample:5},
  {p:11,m:2,blocks:true,thin:true,sample:7},
  {p:7,m:3,blocks:true,thin:false,sample:3},
  {p:17,m:2,blocks:false,thin:true,sample:9},
  {p:29,m:2,blocks:true,thin:false,sample:7},
  {p:41,m:2,blocks:true,thin:false,sample:4}
];
const result=checkOriginalModes(configs);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
