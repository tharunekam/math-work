// A complete group of five needs four free exit bits; each successive
// group adds five free bits. Branching over the exit bits is independent
// of the starting register stack.
const fixed=[..."0101010110011010101"].map(Number),gate=2;
const adv=(s,y)=>2*(s&1)+(y^Number(!!s));
const wire=(s,xs)=>{if(!xs.length)return [];const out=[];for(const b of xs.slice(1)){const y=b^Number(!!s);out.push(y);s=adv(s,y)}out.push(0);return out};
const encode=xs=>{let p=xs;for(let j=0;j<5;j++)p=wire(gate,p);return p};
const dispatch=(s,k,y)=>{let a=0;for(let j=0;j<k;j++){const c=s>>(2*j)&3;a|=adv(c,y)<<(2*j);y=c&1}return a};
const run=(s,k,xs)=>{for(const b of xs)s=dispatch(s,k,b);return s};
let rng=124907;function rand(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng}
const data=[];let prefix=fixed.slice(0,15),free=4;
for(let n=1;n<=3;n++){
 const k=5*n,L=19*n;
 if(prefix.length!==14*n+1||free!==5*n-1||prefix.length+free!==L)throw Error("width");
 const tails=n===1?16:n===2?512:384,other=n===1?1024:n===2?256:128;
 for(let j=0;j<tails;j++){
  const key=n===3?rand()%(2**free):j;
  const suffix=Array.from({length:free},(_,i)=>key>>i&1),full=prefix.concat(suffix),at=run(0,k,full);
  for(let i=0;i<other;i++){const s=n===1?i:rand()%(4**k);if(run(s,k,full)!==at)throw Error("different state")}
 }
 data.push({k,spatial_length:L,specified_bits:prefix.length,unrestricted_bits:free,explicit_marker:prefix.join(""),suffixes_tested:tails,state_suffix_comparisons:tails*other});
 const prog=encode(prefix.concat(Array(free).fill(0)));
 prefix=fixed.concat(prog.slice(0,prefix.length-5));free+=5;
}
console.log(JSON.stringify({mathematical_scope:"Depth 5n has a universal fixed input prefix of 14n+1 symbols followed by any 5n−1 symbols.",data},null,2));