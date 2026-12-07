"use strict";
// node min_ap_111.js. No packages are required. Positions are 0,...,width-1.
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function requireThat(ok,why){if(!ok)throw Error(why);}
function below(mask,bound){
  for(let i=0;i<bound;i++){
    if(mask===0n)return true;
    mask&=mask-1n;
  }
  return false;
}
function search(width,target){
  const rows=primes.map(p=>{
    const length=Math.floor(width/p);
    requireThat(length>0,"row length");
    let mask=0n;
    for(let j=0;j<length;j++)mask|=1n<<BigInt(j*p);
    const count=width-(length-1)*p;
    const masks=Array.from({length:count},(_,start)=>mask<<BigInt(start));
    return {p,length,masks};
  });
  const seen=Array.from({length:primes.length+1},()=>new Set());
  let states=0,attempts=0;
  function visit(i,need,used,path){
    if(!below(used,target))return null;
    if(need===0)return path;
    if(rows.length-i<need)return null;
    const key=(used<<5n)+BigInt(need);
    if(seen[i].has(key))return null;
    seen[i].add(key);states++;
    const skip=visit(i+1,need,used,path);
    if(skip!==null)return skip;
    const row=rows[i];
    if(row.length>=target)return null;
    for(let start=0;start<row.masks.length;start++){
      attempts++;
      const found=visit(i+1,need-1,used|row.masks[start],[...path,[row.p,start]]);
      if(found!==null)return found;
    }
    return null;
  }
  const witness=visit(0,target,0n,[]);
  if(witness!==null){
    const points=new Set();
    requireThat(witness.length===target && new Set(witness.map(a=>a[0])).size===target,"rows");
    for(const [p,start] of witness){
      requireThat(primes.includes(p)&&Number.isInteger(start)&&start>=0,"start");
      for(let j=0;j<Math.floor(width/p);j++){
        const y=start+j*p;
        requireThat(y<width,"progression inside the window");
        points.add(y);
      }
    }
    requireThat(points.size<target,"deficient union");
  }
  return {target,states,attempts,witness};
}
const cases=Array.from({length:18},(_,k)=>search(111,k));
requireThat(cases.every(r=>r.witness===null),"111-slot result");
const negative=search(110,6);
requireThat(negative.witness!==null,"known deficient boundary");
console.log(JSON.stringify({width:111,positions:"0..110",primes,cases,negativeControl:{width:110,...negative}},null,2));
