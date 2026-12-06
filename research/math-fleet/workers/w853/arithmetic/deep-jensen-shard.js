"use strict";
const {makeOracle}=require("./band-permanent");

function fullShard(n,first,options={}) {
  if(!Number.isInteger(n)||n<4||n>22||!Number.isInteger(first)||first<1||first>=n)throw Error("invalid order or first band");
  const {reference,makeBank}=n>=21?require("./band-tangent-reflected"):require("./band-tangent-proposals");
  const bank=options.bank||(n>=21?makeBank(n,first):makeBank(n)), p=BigInt(bank.p), exact=makeOracle(n);
  const id=Array.from({length:n},(_,d)=>d);
  if(exact.value(id,true)!==p)throw Error("natural calibration");
  const fac=[1n];for(let i=1;i<=n-2;i++)fac[i]=fac[i-1]*BigInt(i);
  const countValue=x=>x<=BigInt(Number.MAX_SAFE_INTEGER)?Number(x):String(x);
  const pos=new Uint8Array(n);pos[first]=1;
  const counts=Array.from({length:n},()=>({visited:0,certified:0,newReferences:0,exactLeaves:0}));
  const answers=[];let covered=0n,smallestPositive=null; const certificates=[];
  function placed(){return pos.reduce((acc,w,d)=>{if(w)acc[w-1]=d;return acc;},[]);}
  const cutTotals={inherited:0,adapted:0,exact:0};let maxAbs=0;
  const references=[...bank.raw,bank.first[first]];
  function strictBound(r,w) {
    let value=r.c,next=w;
    for(const d of r.order){const v=pos[d]||next++;value+=r.slope[d]*bank.log[v];}
    if(!Number.isSafeInteger(value))throw Error("unsafe integer");
    maxAbs=Math.max(maxAbs,Math.abs(value));
    return value>0;
  }
  function close(depth,w,how){counts[depth].certified++;cutTotals[how]++;covered+=fac[n-w];}
  function visit(depth,refs) {
    counts[depth].visited++;const w=depth+1, left=n-w;
    for(let j=refs.length-1;j>=0;j--)if(strictBound(refs[j],w)){if(options.trace)certificates.push({placed:placed(),ref:refs[j].profile});close(depth,w,"inherited");return;}
    if(left===1){
      const bands=Array.from(pos,(v,d)=>d?(v||w):0);
      const v=exact.value(bands,true),delta=v-p;
      counts[depth].exactLeaves++;cutTotals.exact++;covered++;
      if(options.trace)certificates.push({placed:placed(),exact:String(v)});
      if(delta<=0n)answers.push({bands,value:String(v)});
      else if(smallestPositive===null||delta<smallestPositive)smallestPositive=delta;
      return;
    }
    let active=refs;
    if(left>=2){
      let next=w;const ascending=Array.from(pos,(v,d)=>!d?0:v||next++);
      let y=0;for(let v=w;v<n;v++)y+=Math.log(v);const mean=Math.exp(y/left);
      // Reference selection is heuristic; every bound using its integer entries is certified.
      const added=[];
      for(const beta of [1,0.5,0]){
        const profile=Array.from(pos,(v,d)=>!d?0:Math.round(64*(v||mean**(1-beta)*ascending[d]**beta)));
        const r=reference(profile,p);counts[depth].newReferences++;
        if(strictBound(r,w)){if(options.trace)certificates.push({placed:placed(),ref:r.profile});close(depth,w,"adapted");return;}
        added.push(r);
      }
      active=refs.concat(added);
    }
    for(let d=1;d<n;d++)if(!pos[d]){pos[d]=w;visit(depth+1,active);pos[d]=0;}
  }
  visit(1,references);
  if(covered!==fac[n-2])throw Error("factorial coverage failed");
  return {n,first,...(options.trace?{certificates}:{}),expected:countValue(fac[n-2]),covered:countValue(covered),identity:String(p),counts,cutTotals,atOrBelow:answers,
    smallestPositiveAmongExactLeaves:smallestPositive===null?null:String(smallestPositive),maxAbsoluteFinalIntegerScore:maxAbs};
}
module.exports={fullShard};if(require.main===module)console.log(JSON.stringify(fullShard(Number(process.argv[2]),Number(process.argv[3]),{trace:process.argv.includes("--trace")}),null,2));