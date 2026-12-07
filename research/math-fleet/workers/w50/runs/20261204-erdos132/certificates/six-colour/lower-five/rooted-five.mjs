export function fiveRoots(four,positive,negative,atlas) {
  const pairs=Array.from({length:5},(_,i)=>Array.from({length:4-i},(_,h)=>[i,i+h+1])).flat();
  const slot=(n,i,j)=>i<j?i*(2*n-i-1)/2+j-i-1:j*(2*n-j-1)/2+i-j-1;
  const pack=(xs,base)=>xs.reduceRight((v,d)=>v*base+d,0);
  const dig=(v,i,b)=>Math.floor(v/b**i)%b;
  const index=new Map(atlas.map(([word,...rest])=>[word,rest]));
  const groups=[]; const total=[0,0,0]; 
  for(const [key,k] of four){
    const recorded=[];
    for(let code=0;code<1296;code++){
      const raw=pairs.map(([i,j])=>j===4?dig(code,i,6):dig(key,slot(4,i,j),8));
      const names=[],rgs=raw.map(c=>{let i=names.indexOf(c);if(i===-1){i=names.length;names.push(c)}return i});
      const entry=index.get(pack(rgs,8));if(!entry)throw Error("uncovered rooted extension");
      const [tag,id,perm,hues]=entry;total[tag]++;
      if(tag===0){const sub=pairs.filter(([a,b])=>a!==id&&b!==id);const tint=raw[slot(5,...sub[0])];
        if(!sub.every(([a,b])=>raw[slot(5,a,b)]===tint))throw Error("false monochrome certificate");
        recorded.push(tag+4*(id+1024*tint));continue;}
      const original=(tag===1?positive:negative)[id],k=Math.max(...original)+1;
      const v=Array.from({length:5},(_,j)=>dig(perm,j,16));
      const map=Array.from({length:k},(_,j)=>names[dig(hues,j,16)]);
      for(let h=0;h<6;h++)if(!map.includes(h))map.push(h);
      if(map.length!==6||new Set(v).size!==5)throw Error("not a pair of full permutations");
      for(const[i,j]of pairs)if(map[original[slot(5,i,j)]]!==raw[slot(5,v[i],v[j])])throw Error("rooted edge mismatch");
      // Two type bits, ten catalogue address bits, fifteen site bits and eighteen hue bits.
      recorded.push(tag+4*(id+1024*(pack(v,8)+32768*pack(map,8))));
    }
    groups.push({key:[k,key],codes:recorded});
  }
  return {total,groups};
}
