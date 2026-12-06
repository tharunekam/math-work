"use strict";

function translationReplay() {
  function valuation(n) {
    if (!n) throw Error("valuation of zero");
    if (n < 0n) n = -n;
    let v = 0;
    while (!(n & 1n)) {n >>= 1n; v++;}
    return v;
  }
  function moments(exponents, d) {
    const row = Array(exponents.length+1).fill(1n);
    for (let i = 0; i < exponents.length; i++) {
      const weight = 1n << BigInt(exponents[i]);
      for (let j = 0; j < exponents.length-i; j++)
        row[j] += BigInt(d+j)*weight*row[j+1];
    }
    return row[0];
  }
  function reconstruct(target) {
    const marks = [];
    for (;;) {
      const value = moments(marks,1);
      if (value === target) return marks;
      if (value > target) return null;
      const next = valuation(target-value);
      if (next < 1 || (marks.length && next <= marks[marks.length-1])) return null;
      marks.push(next);
    }
  }
  function lowPrefix(target, H) {
    const limit = 1n << BigInt(H), mask = limit-1n, marks = [];
    const row = Array(H+1).fill(1n);
    for (;;) {
      const difference = (target-row[0]) & mask;
      if (!difference) return marks;
      const next = valuation(difference);
      if (next < 1 || (marks.length && next <= marks[marks.length-1]))
        throw Error("nonincreasing prefix");
      for (let j=0;j<H-marks.length;j++) {
        row[j] = (row[j]+(BigInt(j+1)*row[j+1] << BigInt(next))) & mask;
      }
      marks.push(next);
    }
  }
  function profiles(coefficients) {
    if (coefficients.length === 2) {
      const [a,b] = coefficients;
      const offset = valuation(a)-valuation(b);
      if (a*(1n<<BigInt(Math.max(0,-offset)))+
          b*(1n<<BigInt(Math.max(0,offset))) !== 0n) return [];
      return [[0,offset]];
    }
    const result = new Map();
    for (let i=0;i<coefficients.length;i++) for (let j=i+1;j<coefficients.length;j++) {
      const a=coefficients[i], b=coefficients[j], v=valuation(a)-valuation(b);
      const leftOffset=Math.max(0,-v), rightOffset=Math.max(0,v);
      const combined=a*(1n<<BigInt(leftOffset))+b*(1n<<BigInt(rightOffset));
      if (!combined) continue;
      const rest=coefficients.map((_,m)=>m).filter(m=>m!==i && m!==j);
      const smaller=[combined,...rest.map(m=>coefficients[m])];
      for(const row of profiles(smaller)) {
        const expanded=Array(coefficients.length);
        expanded[i]=row[0]+leftOffset;expanded[j]=row[0]+rightOffset;
        for(let k=0;k<rest.length;k++)expanded[rest[k]]=row[k+1];
        const normalized=expanded.map(e=>e-expanded[0]);
        result.set(normalized.join(),normalized);
      }
    }
    return [...result.values()];
  }
  let nativeChecks=0,nondegenerate=0,profileLists=0;
  for (const coeff of [[1,1,-1],[3,5,-1],[-3,7,1],[-1,-3,1,1],[-5,1,3,1],[1,1,1,1,-1]]) {
    const cs=coeff.map(BigInt);
    const p=new Set(profiles(cs).map(x=>x.join()));
    profileLists++;
    function recurse(exps) {
      if(exps.length<cs.length){
        for(let e=-3;e<=3;e++)recurse([...exps,e]);
        return;
      }
      nativeChecks++;
      const vals=cs.map((c,i)=>c*(1n<<BigInt(exps[i]+3)));
      if (vals.reduce((a,b)=>a+b,0n)!==0n)return;
      for (let mask=1;mask<(1<<vals.length)-1;mask++){
        let partial=0n;for(let i=0;i<vals.length;i++)if(mask&(1<<i))partial+=vals[i];
        if (!partial)return;
      }
      nondegenerate++;
      if(!p.has(exps.join()))throw Error("unrepresented nondegenerate relation");
    }
    recurse([0]);
  }
  let independentSupports=0, translatedSupports=0, ordinaryMatches=0, prefixChecks=0;
  const baseRows=[];
  for(const base of [[1],[2],[1,2],[3,4]]){
    const n0=moments(base,3);
    if(reconstruct(n0)!==null)throw Error("unexpected exact base");
    const row={base,n0:String(n0),shells:[]};
    for(const H of [12,18,24]){
      if((1n<<BigInt(H))<=n0)continue;
      const low=lowPrefix(n0,H), value=moments(low,1);
      if(value<n0+(1n<<BigInt(H)))throw Error("prefix failed to overshoot by full modulus");
      const shell={H,low,inputs:0};
      function test(high){
        const target=moments([...base,...high],3);
        const reconstructed=lowPrefix(target,H);
        if(reconstructed.join()!==low.join())throw Error("box prefix changed");
        const found=reconstruct(target);
        if(found!==null){ordinaryMatches++;
          if(moments(found,1)!==target)throw Error("incorrect ordinary reconstruction");}
        independentSupports++;prefixChecks++;shell.inputs++;
      }
      for(let a=H;a<2*H;a++){test([a]);
        for(let b=a+1;b<2*H;b++){test([a,b]);
          for(let c=b+1;c<2*H;c++)test([a,b,c]);}}
      row.shells.push(shell);
    }
    for(const offsets of [[0],[0,1],[0,2,5],[0,1,3,8]])for(let h=8;h<=85;h++){
      const target=moments([...base,...offsets.map(e=>h+e)],3);
      if(reconstruct(target)!==null)ordinaryMatches++;
      translatedSupports++;
    }
    baseRows.push(row);
  }
  let parityInterfaces=0, separatedClusters=0, exactLow=0;
  for (let mask=0;mask<2**12;mask++) {
    const marks=[];
    for (let j=0;j<12;j++) if (mask & 2**j) marks.push(j+1);
    if (moments(marks,2)%4n!==1n || moments(marks,4)%4n!==1n ||
        (moments(marks,3)-moments(marks,1))%4n ||
        (moments(marks,5)-moments(marks,3))%4n) throw Error("one-axis obstruction");
    parityInterfaces++;
  }
  for (const base of [[],[1],[1,2]]) for (const lower of [[],[1],[2,3],[4,6,8]]) {
    if (base.some(x=>lower.includes(x))) continue;
    for (const high of [[128],[160,161],[256,310],[256,257,366],[400,401,412]]) {
      const n=base.length+lower.length+high.length, K=16*(n+1);
      if (lower.length && high[0]<=K*Math.max(...lower)) continue;
      const H=2**Math.floor(Math.log2(high[0]));
      const low=[...base,...lower], nLow=moments(low,3), nFull=moments([...low,...high],3);
      const actual=lowPrefix(nLow,H);
      if (nLow>=(1n<<BigInt(H)) || low.some(e=>e>=H) ||
          lowPrefix(nFull,H).join()!==actual.join()) throw Error("top-cluster condition");
      if (actual.reduce((t,e)=>t+e,0)<H) {
        const value=moments(actual,1);
        if(value<nLow) throw Error("negative prefix deficit");
        if(value===nLow) exactLow++;
      }
      separatedClusters++;
    }
  }
  return {parityInterfaces,separatedClusters,exactLow,profileLists,exponentProfilesTested:nativeChecks,nondegenerate,independentSupports,
    translatedSupports,ordinaryMatches,prefixChecks,baseRows};
}

process.stdout.write(JSON.stringify(translationReplay(), null, 2) + "\n");
