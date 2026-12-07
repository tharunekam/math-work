// Recompute the high-order frontier of the Rule 30 prefix permutations.
// Use node next-minimum.js. No packages are required.
function highAtBase(width, least) {
  const size=2**width, mask=size-1, seen=new Uint8Array(size/8);
  const high=[];
  let covered=0;
  for(let start=0;start<size;start++){
    if(seen[start>>>3] & (1<<(start&7))) continue;
    let x=start,p=0;
    do{
      const b=x>>>3, bit=1<<(x&7);
      if(seen[b]&bit) throw Error('Two cycles intersect');
      seen[b]|=bit;
      x=((x^((x<<1)|(x<<2)|3))&mask)>>>0;
      p++;
    }while(x!==start);
    if((p&(p-1))!==0)throw Error('Nondyadic cycle');
    covered+=p;
    if(p>=least) high.push([start,p]);
  }
  if(covered!==size)throw Error('Incomplete base census');
  return high;
}
function after(start,width,ticks) {
  if(width<=32){
    const mask=2**width-1;
    let x=start>>>0;
    for(let n=0;n<ticks;n++) x=(x^((x<<1)|(x<<2)|3))&mask;
    return x>>>0;
  }
  const highmask=2**(width-32)-1;
  let lo=start>>>0,hi=Math.floor(start/2**32);
  for(let n=0;n<ticks;n++){
    hi=(hi^((hi<<1)|(lo>>>31)|(hi<<2)|(lo>>>30)))&highmask;
    lo=(lo^((lo<<1)|(lo<<2)|3))>>>0;
  }
  return hi*2**32+lo;
}
function lift(inputs,width,minPeriod){
  const out=[],bit=2**(width-1),hist={};
  for(const [start,p] of inputs){
    if(2*p<minPeriod)continue;
    const returned=after(start,width,p);
    if(returned!==start && returned!==start+bit)throw Error('Broken lower-prefix return');
    if(returned===start+bit){
      if(2*p>=minPeriod)out.push([start,2*p]);
    }else if(p>=minPeriod){out.push([start,p],[start+bit,p]);}
  }
  for(const [,p] of out)hist[p]=(hist[p]||0)+1;
  return {out,hist};
}
function verifyWitness(x,w,p){
  if(after(x,w,p)!==x || after(x,w,p/2)===x)throw Error('Bad order');
  if(after(x,w-1,p/2)===x%(2**(w-1)))return true;
  throw Error('Lower prefix has not returned');
}
function bounded(target,targetWidth,baseWidth=26){
  const least=target/2**(targetWidth-baseWidth);
  if(!Number.isInteger(least))throw Error('Inexact threshold');
  let states=highAtBase(baseWidth,least);
  const stages=[];
  for(let j=baseWidth+1;j<=targetWidth;j++){
    const threshold=target/2**(targetWidth-j);
    const z=lift(states,j,threshold);
    states=z.out;
    const large=states.find(t=>t[1]>=target);
    stages.push({width:j,threshold,cycleCounts:z.hist,first:large||null});
    if(large){ verifyWitness(large[0],j,large[1]); break; }
  }
  return {target,targetWidth,baseWidth,stages};
}

for (const [period,width] of [[131072,31],[262144,33]]) console.log(JSON.stringify(bounded(period,width),null,2));
