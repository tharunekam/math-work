function validate(h, targets, copies) {
  const H=2*h-2, C=Math.max(...targets.map(Math.abs)), radix=BigInt(2*H*(C+1)+3);
  const row=[], blocks=[];
  let exponent=1n;
  for(let round=0;round<copies;round++) for(const target of targets) {
    const basis=Array.from({length:H},()=>radix**exponent++);
    const V=basis.slice(0,h-2), U=basis.slice(h-2);
    const special=U.reduce((x,y)=>x+y,0n)-V.reduce((x,y)=>x+y,0n)-BigInt(target);
    if(special<=0n) throw Error("positive");
    const site=V.concat(special,U);
    if(U.reduce((x,y)=>x+y,0n)-V.concat(special).reduce((x,y)=>x+y,0n)!==BigInt(target)) throw Error("target");
    blocks.push(site.map(String)); row.push(...site);
  }
  if(new Set(row).size!==row.length) throw Error("duplicate sites");
  const sums=new Set();
  function visit(left,start,sum) {
    if(left===0){if(sums.has(sum))throw Error("B_H collision");sums.add(sum);return;}
    for(let i=start;i<row.length;i++)visit(left-1,i,sum+row[i]);
  }
  visit(H,0,0n);
  return {h,H,targets,copies,radix:String(radix),sites:row.length,distinctUnorderedSums:sums.size};
}
const results=[[2,[0,-1,-2],3],[3,[0,-1,-2],2],[4,[0,-3],1],[5,[0],1],[6,[1],1]].map(([h,t,k])=>validate(h,t,k));
console.log(JSON.stringify(results,null,2));
