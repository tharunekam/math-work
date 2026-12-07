export function fiveAtlas(positive,negative){
  const vertices=[0,1,2,3,4],pairs=vertices.flatMap(i=>vertices.filter(j=>j>i).map(j=>[i,j]));
  function idx(i,j){if(i>j)[i,j]=[j,i];return i*(9-i)/2+j-i-1}
  function perms(xs){return xs.length?xs.flatMap(x=>perms(xs.filter(y=>y!==x)).map(p=>[x,...p])):[[]]}
  const digits=w=>w.reduceRight((z,x)=>8*z+x,0),hex=w=>w.reduceRight((z,x)=>16*z+x,0);
  const choices=perms(vertices),index=new Map;
  const cases=[];
  for(const [family,bank] of [[1,positive],[2,negative]])for(const [id,w]of bank.entries()) {
    for(const p of choices){
      const raw=Array(10),map=[];
      for(const [a,b]of pairs)raw[idx(p[a],p[b])]=w[idx(a,b)];
      const canonical=raw.map(x=>{if(map[x]===undefined)map[x]=map.filter(n=>n!==undefined).length;return map[x]});
      const key=digits(canonical);
      if(!index.has(key))index.set(key,[family,id,hex(p),hex(map)]);
      else if(index.get(key)[0]!==family||index.get(key)[1]!==id)throw Error("different orbits give one word");
    }
  }
  const counts={all:0,too_many:0,mono_four:0,positive:0,signed:0,uncovered:0},ids=[new Set,new Set,new Set];
  function grow(row,k){
    if(row.length<10){for(let i=0;i<=k;i++)grow([...row,i],Math.max(k,i+1));return;}
    counts.all++;
    if(k>6){counts.too_many++;return;}
    const code=digits(row);
    for(let x=0;x<5;x++){
      const sub=pairs.filter(([a,b])=>a!==x&&b!==x).map(([a,b])=>row[idx(a,b)]);
      if(sub.every(c=>c===sub[0])){if(index.has(code))throw Error("published survivor has monochrome K4");counts.mono_four++;cases.push([code,0,x,0,0]);return;}
    }
    const match=index.get(code);
    if(!match){counts.uncovered++;return;}
    const [family,id,perm,hues]=match;ids[family].add(id);
    const orig=family===1?positive[id]:negative[id];
    for(const[a,b]of pairs){const pa=Math.floor(perm/16**a)%16,pb=Math.floor(perm/16**b)%16,h=Math.floor(hues/16**orig[idx(a,b)])%16;if(row[idx(pa,pb)]!==h)throw Error("false edge witness");}
    cases.push([code,...match]);counts[family===1?"positive":"signed"]++;
  }
  grow([],0);
  if(ids[1].size!==positive.length||ids[2].size!==negative.length||counts.uncovered!==0)throw Error("unexpected five-site orbit coverage");
  return {counts,positive_orbits:ids[1].size,negative_orbits:ids[2].size,cases};
}
