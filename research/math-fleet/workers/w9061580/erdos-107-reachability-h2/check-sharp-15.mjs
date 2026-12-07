function inspect(n, table) {
  function* subsets(k, start=0, prefix=[]) {
    if(!k){ yield prefix; return; }
    for(let x=start;x<=n-k;x++) yield* subsets(k-1,x+1,[...prefix,x]);
  }
  const signs=new Map(), key=a=>a.join(',');
  let i=0;
  for(const t of subsets(3)) {const b=table[i++]; if(b!=='0' && b!=='1') throw Error('Invalid sign');signs.set(key(t), b==='1');}
  if(i!==table.length) throw Error('Invalid table size');
  const o=(a,b,c)=>signs.get(key([a,b,c])), chain=(a,s)=>a.slice(0,-2).every((x,i)=>o(x,a[i+1],a[i+2])===s);
  if(!o(6,7,8)||!o(6,7,9)||o(6,8,9)||o(7,8,9)) throw Error('Distinguished packet fails');
  const ends=[new Set(),new Set(),new Set(),new Set()], counts={};
  for(const a of subsets(4)){
    const packet=[o(a[0],a[1],a[2]),o(a[0],a[1],a[3]),o(a[0],a[2],a[3]),o(a[1],a[2],a[3])];
    if(packet.slice(1).filter((x,i)=>x!==packet[i]).length>1) throw Error('More than one sign change');
  }
  for(let k=3;k<=6;k++)for(const b of [false,true]){
    let count=0;
    for(const a of subsets(k)) if(chain(a,b)){
      count++;
      const which=(k===4)?(b?0:1):(k===3&&b)?2:(k===5&&!b)?3:-1;
      if(which>=0) ends[which].add(key([a[0],a[k-1]]));
    }
    counts[(b?'positive':'negative')+k]=count;
  }
  if(counts.positive5 || counts.negative6) throw Error('Forbidden chain');
  for(let j=0;j<4;j+=2) for(const e of ends[j]) if(ends[j+1].has(e)) throw Error('Mixed endpoint');
  return {labels:n,signs:table.length,chains:counts};
}

const table='01101011011001101011011000000000100001011011001111111000110110011111000010000110011000000001101011111000000000100000010010001111111000110100011111000010000100011000000000000000000000010000001111111100110100011111100000000000011000000000111111111111111111111111111111111101101011011111000011111111111011011001111111000000011001111000001011000001100000000000000000000000000111111100000000000111100000100000000000000000000001101111100001111110000010000001111';
console.log(JSON.stringify(inspect(15,table)));
