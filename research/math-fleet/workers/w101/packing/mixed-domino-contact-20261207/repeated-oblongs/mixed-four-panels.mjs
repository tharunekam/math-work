function gridStrip(bank,rules,limit) {
 const mask=k=>1n<<BigInt(k-1),hx=v=>v.toString(16);
 const A=new Map(),sides=[],counts={squarePairs:0,disjointPairs:0,raw:0,refined:0};
 for(const [side,hexes] of Object.entries(bank.bySide)){
  const s=Number(side),group=hexes.map(v=>BigInt('0x'+v)),by=p=>[mask(p),...rules.filter(v=>v[0]===p).map(v=>BigInt('0x'+v[1]))];
  const left=by(s-1),right=by(s);let pairs=0,tests=0,added=0;
  for(let i=0;i<group.length;i++)for(let j=0;j<i;j++){counts.squarePairs++;if(group[i]&group[j])continue;counts.disjointPairs++;pairs++;const squares=group[i]|group[j];for(let a=0;a<left.length;a++){if(left[a]&squares)continue;const tri=squares|left[a];for(let b=0;b<right.length;b++){tests++;if(right[b]&tri)continue;const inventory=tri|right[b];if(inventory>>BigInt(limit))continue;const h=hx(inventory);if(A.has(h))continue;A.set(h,[2*s,h,hexAt(i),hxes(j),hx(left[a]),hx(right[b])]);added++;if(!a&&!b)counts.raw++;else counts.refined++;}}}
  function hxes(i){return hx(group[i]);}sides.push([s,group.length,pairs,tests,added]);
 }
 return {counts,sides,rows:Array.from(A.values())};
}
export {gridStrip};
