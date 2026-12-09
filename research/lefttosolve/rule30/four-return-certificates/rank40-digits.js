'use strict';
function analyse(phases) {
  const bit=(x,i)=>Math.floor(x/2**i)%2;
  const differences=Array(40).fill(0);
  for(let i=0;i<phases.length;i++)for(let j=i+1;j<phases.length;j++){
    let u=Math.abs(phases[i]-phases[j]),v=0;
    while(u%2===0){u/=2;v++;}differences[v]++;
  }
  const groups=new Map;
  for(let i=0;i<40;i++){
    const col=phases.map(x=>bit(x,i)).join('');
    if(!col.includes('1'))continue;
    if(!groups.has(col))groups.set(col,[]);
    groups.get(col).push(i);
  }
  const reps=[...groups.values()].map(g=>g[0]),raw=[];
  for(let mask=0;mask<2**reps.length;mask++){
    const ds=reps.filter((_,i)=>mask>>i&1);
    if(ds.length>6)continue;
    const code=x=>ds.reduce((h,b)=>2*h+bit(x,b),0);
    if(new Set(phases.map(code)).size===phases.length)raw.push(ds);
  }
  const lowClasses=new Map;
  // First four distinct column patterns use representatives 2,21,23,25.
  for(const x of phases){
    const v=reps.reduce((v,b,j)=>v+(bit(x,b)<<j),0),l=v&15,h=v>>4;
    if(!lowClasses.has(l))lowClasses.set(l,[]);
    lowClasses.get(l).push(h);
  }
  if(reps.length!==10||[...lowClasses.keys()].sort((a,b)=>a-b).join(',')!=='0,1,11,13')throw Error('column patterns');
  const kernels=[];
  for(let a=1;a<64;a++)kernels.push([0,a]);
  for(let a=1;a<64;a++)for(let b=a+1;b<64;b++)if((a^b)>b)kernels.push([0,a,b,a^b]);
  let internallyInjective=0,successfulKernels=0;
  for(const K of kernels){
    const rep=h=>Math.min(...K.map(v=>v^h)),range=Array.from({length:64},(_,h)=>h).filter(h=>rep(h)===h);
    // The zeroes at the kernel pivot positions leave a coordinate subspace.
    for(const a of range)for(const b of range)if(!range.includes(a^b))throw Error('quotient representatives');
    const quotient=h=>range.indexOf(rep(h));
    for(const a of range)for(const b of range)if(quotient(a^b)!==(quotient(a)^quotient(b)))throw Error('quotient coding');
    const classes=[0,1,11,13].map(l=>lowClasses.get(l).map(quotient));
    if(classes.some(x=>new Set(x).size!==x.length))continue;
    internallyInjective++;
    function packs(i,used){
      if(i===4)return true;
      for(let shift=0;shift<(i?32:1);shift++){
        const z=classes[i].map(x=>x^shift);
        if(z.every(v=>!used.has(v))&&packs(i+1,new Set([...used,...z])))return true;
      }
      return false;
    }
    if(packs(0,new Set))successfulKernels++;
  }
  const later=[40,42,46,49,53,55,56,57],unconstrained=Array.from({length:18},(_,i)=>i+40).filter(i=>!later.includes(i));
  return {pair_valuations:differences.map((pairs,valuation)=>({valuation,pairs})).filter(a=>a.pairs),
    forbidden_valuations:differences.flatMap((n,i)=>n?[]:[i]).concat(later),
    nonconstant_digit_patterns:[...groups.values()],six_raw_index_sets:raw,high_unknown_digits:unconstrained,
    high_six_dimensional_kernels_considered:kernels.length,kernels_injective_within_each_low_class:internallyInjective,
    kernels_giving_five_linear_readings:successfulKernels};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),j=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  console.log(JSON.stringify(analyse(j.results.find(x=>x.rank===40).residues),null,2));
}
