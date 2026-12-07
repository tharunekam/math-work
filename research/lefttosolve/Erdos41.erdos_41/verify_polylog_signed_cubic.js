"use strict";

function allWords(sites) {
  const words = [];
  const coeffs = [];
  function visit(i, budget, mask, sum, degree) {
    if (i === sites.length) {
      if (mask) words.push({mask, sum, degree, coeffs: coeffs.slice()});
      return;
    }
    for (let c = -budget; c <= budget; c++) {
      coeffs.push(c);
      visit(i+1,budget-Math.abs(c),c ? mask | (1<<i) : mask,sum+c*sites[i],degree+Math.abs(c));
      coeffs.pop();
    }
  }
  visit(0,3,0,0,0);
  return words;
}
function bitCount(x) {
  let n=0;
  for (;x;x&=x-1) n++;
  return n;
}
function choose(n,k) {
  if (k>n) return 0n;
  let c=1n;
  for (let i=1;i<=k;i++) c=c*BigInt(n-i+1)/BigInt(i);
  return c;
}
function checkMoments() {
  const sites=[1,2,4,8,13,21,32,44], n=sites.length, words=allWords(sites);
  const report={sites:n, formal_words:words.length, interval_tests:0, checked_exact_moments:0, checked_conditional_extensions:0};
  for (const [start,width] of [[-81,7],[-25,2],[-2,5],[0,1],[7,3],[19,8],[44,3],[61,14],[83,7]]) {
    const select=words.filter(w=>start<=w.sum && w.sum<start+width);
    const norm=1n<<BigInt(n);
    const derivative=[0n,0n,0n,0n];
    for (let s=0;s<1<<n;s++) {
      const r=bitCount(s);
      if (r>3) continue;
      let charge=0n;
      for (const w of select) if ((w.mask&s)===s) charge+=norm>>BigInt(bitCount(w.mask&~s));
      if(charge>derivative[r]) derivative[r]=charge;
    }
    // Conditional cost of one more supported word, for every possible earlier union.
    for(let u=0;u<1<<n;u++) {
      let raw=0n,upper=0n;
      for(const w of select) raw+=norm>>BigInt(bitCount(w.mask&~u));
      for(let b=0;b<=3;b++) upper+=choose(bitCount(u),b)*derivative[b];
      if(raw>upper)throw Error("conditional extension");
      report.checked_conditional_extensions++;
    }
    const counts=[];
    for (let u=0;u<1<<n;u++) counts.push(BigInt(select.reduce((z,w)=>z+Number((w.mask&u)===w.mask),0)));
    let prev=norm;
    for(let k=1;k<=8;k++) {
      const sum=counts.reduce((v,z)=>v+z**BigInt(k),0n);
      let growth=0n;
      for(let b=0;b<=3;b++) growth+=choose(Math.min(n,3*(k-1)),b)*derivative[b];
      if(sum*norm>growth*prev)throw Error("moment");
      prev=sum;
      report.checked_exact_moments++;
    }
    report.interval_tests++;
  }
  return report;
}
function conflicts(sites) {
  const groups=new Map();
  for(let i=0;i<sites.length;i++) for(let j=i;j<sites.length;j++) for(let k=j;k<sites.length;k++){
    const t=sites[i]+sites[j]+sites[k],mask=(1<<i)|(1<<j)|(1<<k);
    if(!groups.has(t))groups.set(t,[]);
    groups.get(t).push(mask);
  }
  const counts={four_or_fewer:0,five_or_six:0};
  for(const list of groups.values()) for(let i=0;i<list.length;i++) for(let j=0;j<i;j++){
    counts[bitCount(list[i]|list[j])<=4?"four_or_fewer":"five_or_six"]++;
  }
  return counts;
}
function checkAllocation() {
  const sites=[];
  for(let x=1;sites.length<12;x++){
    if(!conflicts([...sites,x]).four_or_fewer)sites.push(x);
  }
  const c=conflicts(sites);
  if(c.four_or_fewer||!c.five_or_six)throw Error("example has wrong collision type");
  const words=allWords(sites), reps=words.filter(w=>w.degree===3&&(w.sum>0||(w.sum===0&&w.coeffs.find(v=>v)!==undefined&&w.coeffs.find(v=>v)>0)));
  const cells=new Map(), width=7;
  for(const w of reps){
    const cell=Math.floor(w.sum/width);
    if(!cells.has(cell))cells.set(cell,[]);
    cells.get(cell).push(w);
  }
  const L=2+Math.ceil(Math.max(...Array.from(cells.values(),x=>x.length))/width);
  const labels=new Set([0]);let maxError=0;
  for(const w of words.filter(w=>w.degree<=2)){
    const val=11*L*w.sum+w.coeffs.reduce((a,b)=>a+b,0);
    if(labels.has(val))throw Error("true pair collision across charges");
    labels.add(val);
  }
  for(const [cell,ws] of cells)for(let j=0;j<ws.length;j++){
    const w=ws[j], label=11*(L*cell*width+j)+4;
    const val=11*L*w.sum+w.coeffs.reduce((a,b)=>a+b,0);
    if(labels.has(label)||labels.has(-label))throw Error("assigned cubic collision");
    labels.add(label);labels.add(-label);maxError=Math.max(maxError,Math.abs(label-val));
  }
  if(labels.size!==words.length+1||maxError>11*L*width+7)throw Error("coverage or discrepancy");
  return {sites,...c,formal_labels:labels.size,residue_labels_degree_three:2*reps.length,cell_width:width,integer_dilation:L,max_absolute_error:maxError};
}
console.log(JSON.stringify({moments:checkMoments(),allocation:checkAllocation()},null,2));
