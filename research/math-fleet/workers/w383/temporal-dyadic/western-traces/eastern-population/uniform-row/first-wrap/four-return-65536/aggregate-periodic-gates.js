'use strict';
const records=[1,3,4,6,7,9,15,16,24,25,27,29,34,36,37,39,41,43,48,49,51,54,55,58,60,63,64,66,69,70,72,74,77,79,80,82,84,86,90,91,93,100,103,104,106,108,111,112,114,119,120,122,124,127,128,133,135,137];
function oddBits(hex,width){
  let v=BigInt('0x'+hex);
  const flags=[];
  for(let j=0;2*j+1<width;j++){
    flags.push(Number((v>>BigInt(2*j+1))&1n));
    v^=(v<<1n)|(v<<2n);
  }
  return flags;
}
function bound(screen,wide) {
  const start=screen.rank,last=58,P=2**start,R=screen.residues;
  const parent=new Set(R),dead=new Set(),pins=new Map(),touched=new Set();
  const pow=r=>1n<<BigInt(r),mod=(m,r)=>m&(pow(r)-1n),id=(r,v)=>r+':'+v;
  const bitsSeen=new Map,at=s=>BigInt('0x'+s);
  for(const q of wide.samples){
    let v=at(q.state);
    for(let dt=0;dt<=8;dt++){
      const m=q.time+dt;
      if(parent.has(m%P)){
        const flags=oddBits(v.toString(16),wide.width);
        bitsSeen.set(m,flags);
      }
      v=(v^((v<<1n)|(v<<2n)))&(pow(wide.width)-1n);
    }
  }
  for(const [n,a] of bitsSeen){
    const m=BigInt(n);
    for(let j=0;j<a.length;j++){
      const s=2*j+1,rank=records.findIndex(x=>x>=s);
      if(rank<start)continue;
      const which=id(rank,mod(m,rank));
      if(records[rank]===s){
        const keep=Number((m>>BigInt(rank))&1n)^a[j];
        if(pins.has(which)&&pins.get(which)!==keep)throw Error('inconsistent record choices '+which);
        pins.set(which,keep);
      }else if(a[j])dead.add(which);
      else continue;
      for(let k=start;k<=rank;k++)touched.add(id(k,mod(m,k)));
    }
  }
  const halves=(from,to)=>records.slice(from,to).filter(n=>n%2).length;
  function best(r,v,h){
    if(dead.has(id(r,v)))return 0;
    if(r===h)return 1;
    if(!touched.has(id(r,v)))return 2**(h-r-halves(r,h));
    const a=best(r+1,v,h),b=best(r+1,v+pow(r),h);
    if(!(records[r]%2))return a+b;
    const k=pins.get(id(r,v));return k===undefined?Math.max(a,b):(k?b:a);
  }
  function passesKnown(n) {
    const m=BigInt(n);
    for(let r=start;r<=last;r++){
      const k=id(r,mod(m,r));
      if(dead.has(k))return false;
      if(pins.has(k)&&pins.get(k)!==Number((m>>BigInt(r))&1n))return false;
    }
    const flags=bitsSeen.get(n);
    if(flags){const j=flags.indexOf(1);if(j>=0&&j<n)return false;}
    return true;
  }
  let next=null;
  // Every candidate in these ascending periods is either witnessed black or
  // still unresolved. The loop stops at the first unresolved positive m>4.
  for(let k=0;k<1024&&next===null;k++)for(const r of R){
    const m=k*P+r;if(m>4&&passesKnown(m)){next=m;break;}
  }
  if(next===null)throw Error('search range exhausted');
  const rankBounds=Array.from({length:last-start+1},(_,i)=>({rank:start+i,
     maximum:R.reduce((v,r)=>v+best(start,BigInt(r),start+i),0)}));
  const N=500000000000,arc=N%P;
  const boundTrillion=Math.floor(N/P)*R.length+Math.max(...R.map(a=>R.filter(b=>(b-a+P)%P<arc).length));
  const Q=pow(last+1),B=BigInt(rankBounds.at(-1).maximum);
  const K=(Q-1n)/B;
  return {base_rank:start,base_count:R.length,physical_finite_unique_positive:8,
    next_unresolved_half_size:next,all_positive_circumferences_through:2*next-1,
    trillion_interval_upper_from_base:boundTrillion,rank_bounds:rankBounds,
    density_bound_numerator:B.toString(),density_bound_denominator:Q.toString(),
    signed_reduction_sparse_child_valid_for_all_positive_k_through:K.toString(),
    per_k_sufficient_N0:'ceil(k*(B+2)*Q/(Q-k*B)), with B and Q from the density bound'};
}
if(typeof module!=='undefined'&&require.main===module){
 const fs=require('node:fs'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
 const check=read(process.argv[2]),wide=read(process.argv[3]);
 console.log(JSON.stringify(bound(check.results.at(-1),wide),null,2));
}
