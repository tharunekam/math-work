"use strict";
const levels=[[14,4,2,15],[62,6,4,63],[254,8,5,255],[1022,10,7,1023],
  [4094,12,9,4095],[16382,14,11,16383],[65534,16,13,65535],[524286,19,15,524287]];
function periodic(g,depth){
  let out=1n,step=BigInt(g);
  for(let i=0;i<depth;i++){out|=out<<step;step*=2n;}
  return out;
}
function baseline(s,g,mask,m){
  let total=0n;
  for(let i=0n;i<g;i++)total+=(s&(mask<<i))>>i;
  return Number(total%m);
}
function shiftThenMask(s,g,mask,m){
  let total=0n;
  for(let i=0n;i<g;i++)total+=(s>>i)&mask;
  return Number(total%m);
}
function chained(s,g,mask,m){
  let total=0n;
  for(let i=0n;i<g;i++){total+=s&mask;s>>=1n;}
  return Number(total%m);
}
function sample(width,first,cut){
  const a=new Uint8Array(width);a.fill(1);
  for(let p=3;p<=cut;p+=2){
    let prime=true;
    for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break;}
    if(!prime)continue;
    const j=((p-(2*first+1)%p)*((p+1)/2))%p;
    for(let i=j;i<width;i+=p)a[i]=0;
  }
  let s=0n,oracle=0,words=[];
  for(let lo=0;lo<width;lo+=32){
    let word=0;
    for(let j=0;j<32&&lo+j<width;j++){if(a[lo+j])word|=1<<j;oracle+=a[lo+j];}
    words.push((word>>>0).toString(16).padStart(8,"0"));
  }
  s=BigInt("0x"+words.reverse().join(""));
  return {s,oracle};
}
function benchmark(reps=48){
  const results=[];
  for(let t=0;t<levels.length;t++){
    const [cap,g,d,m]=levels[t],mask=periodic(g,d),previous=t?levels[t-1][0]:0;
    const spans=[previous+1,Math.floor((cap+previous+1)/2),cap];
    const inputs=[];
    for(const width of spans)for(const origin of [0,603702,131072031])for(const cutoff of [13,89,1823])
      inputs.push(sample(width,origin,cutoff));
    const funcs=[baseline,shiftThenMask,chained],elapsed=[0,0,0];
    for(let pass=0;pass<reps;pass++)for(let n=0;n<3;n++){
      const mode=(n+pass)%3,start=Date.now(),fn=funcs[mode];
      for(const v of inputs)if(fn(v.s,BigInt(g),mask,BigInt(m))!==v.oracle)throw Error("Mismatch");
      elapsed[mode]+=Date.now()-start;
    }
    results.push({maximum:cap,spans,samples:inputs.length,reps,checked:inputs.length*3*reps,
      original_ms:elapsed[0],shift_then_mask_ms:elapsed[1],chained_ms:elapsed[2]});
  }
  return results;
}
module.exports={benchmark};
if(require.main===module)console.log(JSON.stringify(benchmark(Number(process.argv[2]??48))));
