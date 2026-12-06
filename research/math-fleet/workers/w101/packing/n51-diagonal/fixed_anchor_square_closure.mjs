// Prepare a compact catalogue lookup for donor inventories contained in a
// fixed remainder. The low 12 bits index all permitted low-bit submasks.
export function rectangularSubsetIndex(raw) {
 const buckets=Array.from({length:4096},()=>[]),seen=new Set();
 for(const r of raw){
  const key=r.width+"/"+r.height+"/"+r.mask;if(seen.has(key))continue;seen.add(key);
  const a=Number(r.bits&4294967295n),b=Number((r.bits>>32n)&4294967295n);
  if(r.bits>>64n)throw Error("Expected at most 64 labels");
  buckets[a&4095].push([a,b,r]);
 }
 return function permitted(rem){
  const lo=Number(rem&4294967295n),hi=Number(rem>>32n),free=lo&4095,out=[];
  for(let z=free;;z=(z-1)&free){for(const [a,b,r] of buckets[z])if(!(a&~lo)&&!(b&~hi))out.push(r);if(!z)break;}
  return out;
 };
}

// Enumerate any number of whole squares inside one fixed complement. Every
// donor may be joined recursively along full sides. Rectangle caps are
// reported; every returned partition, including partial-search witnesses,
// uses only genuine geometries in the declared donor catalogue.
export function coverFixedRemainder(target,first,fetchDonors,closure,stateCap=100000,pairCap=1000000,onSquare=null) {
 if(!first||first===target||(first&~target))throw Error("Invalid anchor");
 const mask=target^first,donors=fetchDonors(mask);let area=0;
 for(let m=mask,k=1;m;m>>=1n,k++)if(m&1n)area+=k*(k+1);
 const bound=Math.floor(Math.sqrt(area)),r=closure(mask,bound,bound,donors,stateCap,pairCap,"inventory",true);
 if(onSquare)for(const row of r.squares)onSquare(row);
 const squares=r.squares.map(x=>BigInt("0x"+x.mask)),cols=Array.from({length:64},()=>[]);
 for(const m of squares)for(let z=m,k=0;z;z>>=1n,k++)if(z&1n)cols[k].push(m);
 let nodes=0;const trail=[],memo=new Set();
 function cover(need){
  if(!need)return true;if(memo.has(need))return false;nodes++;
  let options=null;
  for(let z=need,k=0;z;z>>=1n,k++)if(z&1n){
   const a=[];for(const sq of cols[k])if(!(sq&~need)){a.push(sq);if(options&&a.length>=options.length)break;}
   if(!a.length){memo.add(need);return false;}if(!options||a.length<options.length)options=a;
  }
  for(const m of options){trail.push(m);if(cover(need^m))return true;trail.pop();}
  memo.add(need);return false;
 }
 const success=cover(mask);
 return {anchor:first.toString(16),target:target.toString(16),area,bound,donors:donors.length,
   rectangles:r.states,pairs:r.pairs,closure:r.status,squares:squares.length,nodes,
   witness:success?[first.toString(16),...trail.map(m=>m.toString(16))]:[]};
}