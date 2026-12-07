function fastVacuumCap(depth, checkpoint = ()=>{}) {
  const step = [[0,2,3,3],[2,0,1,1]];
  const compose = [new Uint8Array(256),new Uint8Array(256)];
  const cycles=[];
  for(let code=0;code<256;code++){
    for(let b=0;b<2;b++){let out=0;for(let s=0;s<4;s++)out|=step[b][code>>(2*s)&3]<<(2*s);compose[b][code]=out;}
    let used=0, cs=[];
    for(let s=0;s<4;s++){
      let z=s,path=[];
      while(!(used&(1<<z))){used|=1<<z;path.push(z);z=code>>(2*z)&3;}
      const i=path.indexOf(z);if(i>=0)cs.push([z,path.length-i]);
    }cycles.push(cs);
  }
  function next(y) {
    const m=y.length;
    let code=compose[y[0]][228];
    for(let i=m-1;i>0;i--)code=compose[y[i]][code];
    const out=[];
    for(const [s,q] of cycles[code]){
      const n=m*q,x=new Uint8Array(n);
      let state=s, phase=0;
      x[0]=state>>1;state=step[y[0]][state];phase=m-1;
      for(let i=n-1;i>0;i--){x[i]=state>>1;state=step[y[phase]][state];if(--phase<0)phase=m-1;}
      if(state!==s)throw Error('incomplete inverse cycle');
      phase=0;let prev=x[n-1];
      for(let i=0;i<n;i++){const follow=i+1<n?x[i+1]:x[0];if((prev^(x[i]|follow))!==y[phase])throw Error('forward replay');prev=x[i];if(++phase===m)phase=0;}
      out.push(x);
    }return out;
  }
  function maxCap(x) {
    const m=x.length,z=x.indexOf(0);if(z<0)throw Error('constant');
    let p=z+1;if(p===m)p=0;
    let run=0,max=0;
    for(let j=0;j<m;j++){
      let after=p+1;if(after===m)after=0;
      if(x[p])run++;else{max=Math.max(max,(run+x[after])>>1);run=0;}p=after;
    }return max;
  }
  let layer=[Uint8Array.from([1])],necklaces=0,configurations=0,first={},rec=[],upper=0,histogram=[];
  for(let d=1;d<=depth;d++){
    const following=[];for(const parent of layer)for(const child of next(parent))following.push(child);
    layer=following;necklaces+=layer.length;let H=0;
    for(const w of layer){configurations+=w.length;H=Math.max(H,maxCap(w));}
    histogram[H]=(histogram[H]||0)+1;
    for(let h=upper+1;h<=H;h++)first[h]=d;upper=Math.max(upper,H);
    if(d<=100||d%1000===0||d===depth)rec.push({d,necklaces:layer.length,maxUnboundedFirstCap:H});
    if(d%100000===0)checkpoint({d,necklaces,configurations,first:{...first}});
  }
  return {depth,necklaces,configurations,firstUnboundedTimeByHeight:first,countOfDelaysByLargestFirstCap:histogram,checkpoints:rec};
}
const depth=Number(process.argv[2] || 999999);
const data=fastVacuumCap(depth);
if(depth===999999 && (data.necklaces+1!==36570200 || data.configurations+2!==3636105218)) throw Error("Earlier vacuum census mismatch");
console.log(JSON.stringify(data,null,2));
