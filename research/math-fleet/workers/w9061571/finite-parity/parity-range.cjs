"use strict";
function primesTo(bound) {
  const phi=Array.from({length:bound+1},(_,i)=>i);
  for(let p=2;p<=bound;p++)if(phi[p]===p)for(let m=p;m<=bound;m+=p)phi[m]-=phi[m]/p;
  return phi;
}
function zeroBits(mask,lo,hi){
  let rest=(((1n<<BigInt(hi+1))-1n)^mask)>>BigInt(lo);
  const hits=[];
  for(let offset=lo;rest;offset+=32) {
    let chunk=Number(rest&0xffffffffn)>>>0;
    while(chunk){const j=31-Math.clz32(chunk&(-chunk));hits.push(offset+j);chunk=(chunk&(chunk-1))>>>0;}
    rest>>=32n;
  }
  return hits;
}
function crossCheck(hi,lo,bound,expectedEven,expectedOdd,detail) {
  const flags=new Uint8Array(hi+1), special=new Map(Object.keys(detail).map(n=>[Number(n),[]]));
  let allTriples=0, windowTriples=0;
  for(let y=1;y<=bound;y++){
    let rem=y,phi=y;
    for(let p=2;p*p<=rem;p++)if(rem%p===0){phi-=phi/p;while(rem%p===0)rem/=p;}
    if(rem>1)phi-=phi/rem;
    const weight=y*phi;
    for(let x=0;x**4+weight<hi;x++){
      const off=x**4+weight,m=x%2===0?1:2;
      for(let z=1,t=1;off+t<=hi;z++,t+=z){
        const n=off+t;flags[n]|=m;allTriples++;
        if(n>=lo)windowTriples++;
        if(special.has(n))special.get(n).push([x,y,z]);
      }
    }
  }
  const a=[],b=[];for(let n=lo;n<=hi;n++){if(!(flags[n]&1))a.push(n);if(!(flags[n]&2))b.push(n);}
  if(a.join()!==expectedEven.join()||b.join()!==expectedOdd.join())throw Error("literal independent parity replay");
  const key=q=>q.map(x=>x.join(",")).sort().join(";");
  for(const [n,v] of special)if(key(v)!==key(detail[n]))throw Error("literal independent exception triples");
  return {method:"Trial-division Euler factors and literal triple iteration with independent triangular increments",allTriples,windowTriples,matching_complete_exception_lists:special.size};
}

function main(){
  const hi=1000000,lo=100001,bound=13000,phi=primesTo(bound),clip=(1n<<BigInt(hi+1))-1n;
  if(BigInt(bound)**3n<=2n*BigInt(hi)**2n)throw Error("weight bound");
  let triangles=0n,base=0n;const ys=[];
  for(let z=1;z*(z+1)/2<=hi;z++)triangles|=1n<<BigInt(z*(z+1)/2);
  for(let y=1;y<=bound;y++)if(y*phi[y]<hi){ys.push(y);base|=(triangles<<BigInt(y*phi[y]))&clip;}
  let even=0n,odd=0n;for(let x=0;x**4<hi;x++){const m=(base<<BigInt(x**4))&clip;if(x%2===0)even|=m;else odd|=m;}
  const missingEven=zeroBits(even,lo,hi), missingOdd=zeroBits(odd,lo,hi);
  const detail={};
  for(const n of [...missingEven,...missingOdd]){
    const reps=[];for(let x=0;x**4<n;x++)for(const y of ys){const rem=n-x**4-y*phi[y];if(rem<=0)continue;const u=Math.floor(Math.sqrt(8*rem+1)),z=(u-1)/2;
      if(u*u===8*rem+1&&Number.isSafeInteger(z)&&z>0)reps.push([x,y,z]);}
    if(reps.length<2)throw Error("two-triple coverage");
    if(reps.some(([x])=>(missingEven.includes(n)?x%2===0:x%2===1)))throw Error("wrong missing parity");
    detail[n]=reps;
  }
  return {from:lo,through:hi,proven_sufficing_y_bound:bound,eligible_y_count:ys.length,largest_eligible_y:ys.at(-1),missingEven,missingOdd,complete_exact_triples_for_omissions:detail,independent:crossCheck(hi,lo,bound,missingEven,missingOdd,detail)};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports=main;
