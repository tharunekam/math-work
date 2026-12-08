// Enumerate the next weight once, by deleting the largest occupied site.
export function higherPhysical(base){
  const masks=Array.from({length:45},(_,j)=>{const out=[];
    for(let d=1;3*d<=j;d++){let l=0,h=0;for(let i=1;i<=3;i++){const p=j-i*d;if(p<32)l|=1<<p;else h|=1<<(p-32);}out.push([l,h]);}return out;});
  const next=[];
  for(const w of base){
    const lo=w|0,hi=Math.floor(w/2**32),m=hi?63-Math.clz32(hi):31-Math.clz32(lo);
    for(let j=m+1;j<45;j++){
      let okay=true;for(const [l,h] of masks[j])if((lo&l)===l&&(hi&h)===h){okay=false;break;}
      if(okay)next.push(w+2**j);
    }
  }
  next.sort((a,b)=>a-b);for(let i=1;i<next.length;i++)if(next[i]<=next[i-1])throw Error('nondistinct extensions');
  return Float64Array.from(next);
}
