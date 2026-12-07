export function testThreeLeaves(assemble,verify,raw) {
  let randomState=541, positives=0;
  const rand=n=>{randomState=(Math.imul(1664525,randomState)+1013904223)>>>0;return randomState%n;};
  for(let trial=0;trial<60;trial++){
    const rows=[],seeds=[];
    for(let k=1;k<=12;k++)seeds.push([k,k+1,1n<<BigInt(k-1)]);
    for(let j=0;j<15;j++){
      const w=2+rand(15),h=2+rand(15),m=1n<<BigInt(rand(12));
      rows.push([w,h,m.toString(16)]);seeds.push([w,h,m]);
    }
    const known=new Set(),target=new Set();
    function join(a,b){
      const res=[];
      if(a[2]&b[2])return res;
      for(const [x,y] of [[a[0],a[1]],[a[1],a[0]]])for(const [w,h] of [[b[0],b[1]],[b[1],b[0]]])
        if(x===w&&y+h<=30)res.push([x,y+h,a[2]|b[2]]);
      return res;
    }
    function collect([w,h,m]){if(w===h&&w<=30&&(m>>5n))target.add(m.toString(16));}
    for(const seed of seeds)collect(seed);
    for(let i=0;i<seeds.length;i++)for(let j=i+1;j<seeds.length;j++)for(const r of join(seeds[i],seeds[j])){
      collect(r);for(let k=0;k<seeds.length;k++)for(const z of join(r,seeds[k]))collect(z);
    }
    const computed=new Set(assemble(rows,12,6,30,known).positive.map(x=>x.mask));
    if(computed.size!==target.size||[...target].some(m=>!computed.has(m)))throw Error("Independent join mismatch");
    positives+=target.size;
  }
  const catalogue=new Map(raw.map(r=>[Math.min(r[0],r[1])+"/"+Math.max(r[0],r[1])+"/"+r[2],r]));
  const sample=assemble(raw,19,1,50,new Set()).positive;
  for(const r of sample)verify(r,catalogue);
  if(!sample.length)throw Error("Missing graphical control");
  return {finiteComparisons:60,positiveMasksAcrossComparisons:positives,physicalControlLayouts:sample.length};
}