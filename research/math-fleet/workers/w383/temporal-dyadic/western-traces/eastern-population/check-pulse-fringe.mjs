function fringe(w,start=16,limit=300000){
 let e=3n,c=1n;
 function west(j,a,b){return a^(j%2 ? ((a<<1n)&~(b<<2n)) : (~(a<<1n)&(b<<2n)))}
 for(let j=0;j<start;j++){let n=west(j,c,e);e=c;c=n}
 const lg=x=>x.toString(2).length-1;
 let L=lg(c);if(lg(e)!==L)throw Error('wrong base');
 const ahead=(x,L,w)=>L>=w-1?x>>BigInt(L-w+1):x<<BigInt(w-1-L);
 let A=Number(ahead(e,L,w)),B=Number(ahead(c,L,w)),mask=2**w-1;
 const queue=[[A,B]], seen=new Set;let depth=0, exits=0, bad=[];
 for(let ii=0;ii<queue.length;ii++){
  let [aa,bb]=queue[ii];let k=aa*(mask+1)+bb;if(seen.has(k))continue;seen.add(k);if(seen.size>limit)return {w,start,limit};
  // Two lower bits on each word, all possible. New top w positions at L+3 require bits down to L+4-w, using up to four shifts from the old current and five from old east.
  for(let extra=0;extra<16;extra++){
   let u=BigInt(aa*4+(extra&3)),v=BigInt(bb*4+((extra>>2)&3));let old=lg(v);
   let hist=[];
   for(let j=0;j<4;j++){let n=west(j,v,u);u=v;v=n;hist.push(lg(v)-old)}
   if(lg(u)!==old+3||lg(v)!==old+3){bad=[aa,bb,extra,hist];return {w,start,states:seen.size,bad}}
   const a=Number(ahead(u,old+3,w)),b=Number(ahead(v,old+3,w));
   if(!seen.has(a*(mask+1)+b))queue.push([a,b])
  }
 }
 return {w,start,states:seen.size,ok:true,seen:[...seen].sort((a,b)=>a-b)}
}
const certificate=fringe(3);
if(!certificate.ok||certificate.states!==8||String(certificate.seen)!=='36,37,46,47,54,55,62,63') throw Error('westward fringe failed');
let first=new Set([-2,0]);
const check=(j)=>((j%2)+2)%2;
const values=[[-2,0],[-1,1],[-2,-1,1,2],[2,3],[4]];
for(const expected of values){
  if(String([...first].sort((a,b)=>a-b))!==String(expected))throw Error('checkerboard mismatch');
  const x=j=>check(j)^Number(first.has(j));
  const next=new Set();
  for(let j=Math.min(...first)-1;j<=Math.max(...first)+1;j++)if((x(j-1)^(x(j)|x(j+1)))!==check(j))next.add(j);
  first=next;
}
console.log(JSON.stringify({certificate,transitions:certificate.states*16,checked_rows:values}));
