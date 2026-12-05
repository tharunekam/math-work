function cut(m) {
  let cuts=0;
  for(let mask=1;mask<2**m-1;mask++) {
    const bits=Array.from({length:m},(_,i)=>(mask>>i)&1);
    let boundary=0;
    for(let i=0;i<m;i++) for(const j of [1,2]) boundary+=bits[i]^bits[(i+j)%m];
    const size=bits.reduce((a,b)=>a+b,0);
    if(boundary<4 || (boundary===4 && size!==1 && size!==m-1)) throw Error('cut');
    cuts++;
  }
  return cuts;
}
function symbolic(m) {
  const K=BigInt(24*m+41), b=Array.from({length:m},(_,i)=>K**BigInt(i+1)),
        U=K**BigInt(m+1), x0=U-b[m-2]-b[m-1];
  const x=b.map((v,i)=>U+BigInt(i+1)-b[(i+m-1)%m]-v);
  const verts=[...b,x0,...x], colors=[];
  const band=i=>Math.min(2,Math.floor(3*i/m));
  for(let i=0;i<m;i++) colors.push((band(i)+1)%3);
  colors.push(band(m-1));
  for(let i=0;i<m;i++) colors.push(band(i));
  const pairs=new Map(), triples=new Set();
  for(let i=0;i<verts.length;i++) for(let j=i;j<verts.length;j++) {
    const pair=verts[i]+verts[j];
    if(pairs.has(pair)) throw Error('B2');pairs.set(pair,[i,j]);
    for(let k=j;k<verts.length;k++) {
      const triple=pair+verts[k];if(triples.has(triple))throw Error('B3');triples.add(triple);
    }
  }
  let unit=0, good=0;
  for(const [z,[a,b]] of pairs) {
    const low=pairs.get(z-1n);if(!low) continue;
    const [c,d]=low;
    if(new Set([a,b,c,d]).size!==4) throw Error('ordinary');
    unit++;
    if(colors[a]!==colors[b] && colors[c]!==colors[d] &&
       colors[a]+colors[b]===colors[c]+colors[d]) good++;
  }
  if(unit!==m || good<m-6)throw Error('rainbow rows');
  return [verts.length,triples.size,unit,good];
}
let numCuts=0;
for(const m of [5,7,9,11,13]) numCuts+=cut(m);
const cases=Array.from({length:14},(_,i)=>symbolic(2*i+5));

console.log({numCuts, blocks:cases.length, triples:cases.reduce((a,r)=>a+r[1],0), last:cases.at(-1)});
