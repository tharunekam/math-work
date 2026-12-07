function preimages(y) {
  const m=y.length,back=(s,b)=>((b^((s>>1)|(s&1)))<<1)|(s>>1);
  const ret=[0,1,2,3].map(start=>{let s=start;for(let i=0;i<m;i++)s=back(s,y[(m-i)%m]);return s;});
  const done=new Set(),out=[];
  for(let state=0;state<4;state++){
    let s=state,trail=[];
    while(!done.has(s)&&!trail.includes(s)){trail.push(s);s=ret[s];}
    const j=trail.indexOf(s);for(let t of trail)done.add(t);if(j<0)continue;
    const length=(trail.length-j)*m,v=new Uint8Array(length);let z=s;
    for(let t=0;t<length;t++){const i=(length-t)%length;v[i]=z>>1;z=back(z,y[i%m]);}
    if(z!==s)throw Error('return map');
    for(let i=0;i<length;i++)if((v[(i+length-1)%length]^(v[i]|v[(i+1)%length]))!==y[i%m])throw Error('wrong preimage');
    out.push(v);
  }
  return out;
}
function capMask(x) {
  const m=x.length;
  let mask=0;
  for(let i=0;i<m;i++){
    let left=0,right=0;
    while(left<m && x[(i-1-left+2*m)%m])left++;
    while(right<m && x[(i+right)%m])right++;
    if(left===m)throw Error('constant black preimage');
    const k=Math.min(left,right+x[(i+right+1)%m]);
    if(k>=30)throw Error('extend exact height bitmask');
    mask|=1<<k;
  }
  return mask;
}
function extinctionCaps(depth) {
  let layer=[Uint8Array.from([1])],counts=new Map(),first=new Map(),examples=new Map(),reg=[],max=0,total=0,firstHits={};
  for(let d=1;d<=depth;d++){
    layer=layer.flatMap(preimages);
    let mask=0;
    for(let word of layer)mask|=capMask(word);
    total+=layer.length;max=Math.max(max,layer.length);
    counts.set(mask,(counts.get(mask)||0)+1);if(!first.has(mask))first.set(mask,d);
    for(let k=1;k<30;k++)if((mask&(1<<k))&&!Object.hasOwn(firstHits,k))firstHits[k]=d;
    if(d<=100||d%1000===0)reg.push({d,necklaces:layer.length,possibleExactFirstCapMask:mask});
  }
  return {depth,necklaces:total,peakLayer:max,firstUnboundedTimeByHeight:firstHits,types:[...counts].map(([mask,n])=>({mask,count:n,first:first.get(mask)})),checkpoints:reg};
}
function directCap(x,i){const m=x.length;for(let h=1;h<=m+1;h++){let good=!!(x[(i+h-1)%m]||x[(i+h)%m]);for(let j=-h;j<=h-2 && good;j++)good=!!x[(i+j+2*m)%m];if(!good)return h-1;}throw Error('all black');}
function ringCheck(m,depth){
 const mask=2**m-1,physical=Array(depth+1).fill(0),reverse=Array(depth+1).fill(0);
 for(let v=0;v<mask;v++){const x=Array.from({length:m},(_,j)=>(v>>>j)&1),heights=x.reduce((out,_,j)=>out|(1<<directCap(x,j)),0);if(heights!==capMask(x))throw Error('cap formula');let z=v;
  for(let d=1;d<=depth;d++){z=(((z<<1|z>>>(m-1))^(z|(z>>>1|(z&1)<<(m-1))))&mask)>>>0;if(!z)break;if(z===mask){physical[d]|=heights;break;}}
 }
 let layer=[Uint8Array.from([1])];for(let d=1;d<=depth;d++){layer=layer.flatMap(preimages).filter(y=>m%y.length===0);for(let x of layer)reverse[d]|=capMask(x);}
 if(JSON.stringify(physical)!==JSON.stringify(reverse))throw Error('ring mismatch');
 return {width:m,fullPhysicalStatesChecked:2**m,depth};
}
const depth=Number(process.argv[2] || 100000);
const inverse=extinctionCaps(depth);
const rings=[6,9,12,15,16].map(m=>ringCheck(m,64));
console.log(JSON.stringify({inverse,rings},null,2));
