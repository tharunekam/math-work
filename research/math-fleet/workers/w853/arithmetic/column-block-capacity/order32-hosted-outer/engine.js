"use strict";
function makeEngine(F, fastSource, loader, criterion, pricing, lowCounter, banks, names) {
  const stock=loader(F),target=F["prefix-search.js"],before="for(let d=1;d<n;d++)if(!placed[d]",after="for(let d=n-1;d>=1;d--)if(!placed[d]";
  if(!target.includes(before))throw Error("unknown prefix search source");
  const reversed=target.replace(before,after),quick=loader({...F,"prefix-search.js":reversed,"four-block-certificate.js":fastSource});
  const refs=names.map(k=>{if(!banks[k])throw Error("unknown Gibbs reference");return banks[k];});
  const cheap=criterion.kernel(quick,pricing,refs),original=criterion.kernel(stock,pricing,refs);
  const search=criterion.generator(stock,quick,reversed,cheap);
  const P=stock.get("./natural-normalized-21-169.json").rows.find(r=>r.order===32).permanent;
  const low=lowCounter(32,184),block=stock.get("./four-block-certificate");
  if(stock.energy.find(r=>r.n===32).finalThreshold!==186)throw Error("incorrect energy theorem");
  function factorial(k){let f=1n;for(let i=2;i<=k;i++)f*=BigInt(i);return f;}
  function profile(w){const f=Array(32).fill(0);w.forEach((d,i)=>{if(d<1||d>31||!Number.isInteger(d)||f[d])throw Error("word");f[d]=i+1;});return f;}
  function propose(prefix,budget){const p=search(prefix,budget),r=cheap.check(p);return {n:32,prefix,referenceInners:refs.map(x=>x.inner),p,r};}
  function priced(z,prefix){
    if(z.n!==32||z.p.n!==32||z.p.analyticEnergy!=="reflection-scale-panel"||JSON.stringify(z.p.fixedPrefix)!==JSON.stringify(prefix)||JSON.stringify(z.prefix)!==JSON.stringify(prefix)||JSON.stringify(z.referenceInners)!==JSON.stringify(refs.map(x=>x.inner)))throw Error("packet identity");
    const r=original.check(z.p);
    if(JSON.stringify(r)!==JSON.stringify(z.r)||r.identity!=="0"||BigInt(r.strict)+BigInt(r.open)!==factorial(31-prefix.length))throw Error("original pricing or factorial discrepancy");
    return r;
  }
  function bounded(f,groups){const g=block.tangent(f,block.columnWeights(f),groups,P);
    return g.status==="bound"?{strict:g.base[0]>g.base[1],margin:String(1000000000000n*g.base[0]/g.base[1]-1000000000000n),numerator:String(g.base[0]),denominator:String(g.base[1])}:null;}
  function inspect(z,r,archive,budget){
    const residual=[],children=[],unresolved=[],supplements=[];
    for(const w of z.p.open){if(w.length<z.prefix.length||!z.prefix.every((d,i)=>w[i]===d))throw Error("open prefix outside packet");
      if(w.length<31){residual.push({word:w,strict:false});if(low.prefix(w,184)>0n){if(w.length===z.prefix.length)throw Error("no structural progress");children.push(w);}continue;}
      const f=profile(w),six=bounded(f,[8,5,3,3,5,8]);
      residual.push({word:w,strict:!!six?.strict,margin:six?.margin??null});
      if(six?.strict||low.prefix(w,184)===0n)continue;
      let direct=null;for(const groups of [[5,4,4,3,3,4,4,5],[7,3,3,3,3,3,3,7]]){const h=bounded(f,groups);if(h?.strict){direct={word:w,kind:"block",groups,numerator:h.numerator,denominator:h.denominator};break;}}
      if(!direct){let last=31;while(last>0&&f[last]===last)last--;if(last<=5){const v=stock.get("./sparse-inner-minors").minor(32,f.slice(0,last+1));if(v>BigInt(P))direct={word:w,kind:"sparse",permanent:String(v)};}}
      if(direct)supplements.push(direct);else unresolved.push(w);
    }
    return {receipt:{prefix:z.prefix,banks:names,budget,archive,...r,residual},children,unresolved,supplements};
  }
  return {propose,priced,inspect,low:p=>low.prefix(p,184),factorial};
}
module.exports={makeEngine};