'use strict';
const labels = Array.from({length: 12}, (_,i) => i === 4 ? 10 : i === 10 ? 4 : i);
const sumColor = (a,b) => a === 11 ? 2*b%11 : b === 11 ? 2*a%11 : (a+b)%11;
const spokes = [4099,4108,4144,4288,4864,7168];
const completion = new Set(spokes);
for (let j=0;j<13;j++) {
  for (let i=0;i<j;i++) {
    const m=(1<<i)|(1<<j);
    if (!spokes.some(s=>(s&m)===m)) completion.add(m);
  }
}
const colors=new Map();
for (const m of completion) {
  const tips=labels.filter((_,i)=>(m&(1<<i))!==0);
  if (tips.length!==2) throw Error('missing pair of tips');
  colors.set(m,sumColor(...tips));
}
const assert=(b,reason)=>{if(!b) throw Error(reason)};
const hist=Array(11).fill(0);
let nontrivial=0;
for (const [m,c] of colors) {
  hist[c]++;
  for(const [n,d] of colors) if(m<n && (m&n)!==0) {
    assert(c!==d,'monochromatic intersection'); nontrivial++;
  }
}
const clique=[...colors.keys()].filter(m=>(m&1)!==0);
assert(colors.size===66 && Math.min(...hist)===6 && clique.length===11,'unexpected count');
assert(new Set(clique.map(m=>colors.get(m))).size===11,'repeated color through tip 0');
const result={model:'completed six triples with common point 12 and paired tips (2j,2j+1)',tip_labels:labels,spoke_colors:spokes.map(m=>colors.get(m)),lines:colors.size,conflicting_unordered_line_pairs:nontrivial,color_class_sizes:hist,tip_zero_clique:clique.sort((a,b)=>a-b),chromatic_number:11};

console.log(JSON.stringify(result,null,2));
