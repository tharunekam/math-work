function survey(size) {
  const points = Array.from({length:size*size}, (_,i) => [Math.floor(i/size),i%size]);
  const edges = [];
  for(let i=0;i<points.length;i++) for(let j=0;j<i;j++) {
    const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1];
    const d=dx*dx-dx*dy+dy*dy;
    if(d%3!==0) edges.push([(1<<i)|(1<<j),d]);
  }
  let minimum=null, maximumExcess=0, violations=0, screened=0;
  const bySize={}, examples={};
  for(let mask=1;mask<2**points.length;mask++){
    const selected=points.filter((_,i)=>mask&(1<<i));
    if(selected.length<2)continue;
    screened++;
    let greatest=0,count=0;
    for(const [bits,d] of edges)if((mask&bits)===bits){
      if(d>greatest){greatest=d;count=1;}else if(d===greatest){count++;}
    }
    if(count>selected.length){
      if (!examples[selected.length] || examples[selected.length].pairs<count) examples[selected.length]={sites:selected,squaredLength:greatest,pairs:count};
      violations++;maximumExcess=Math.max(maximumExcess,count-selected.length);
      bySize[selected.length]=(bySize[selected.length]||0)+1;
      if(!minimum||selected.length<minimum.sites.length)minimum={sites:selected,squaredLength:greatest,pairs:count};
    }
  }
  return {basis:'x^2-xy+y^2',points:points.length,screened,violations,bySize,examples,maximumExcess,minimum};
}

console.log(JSON.stringify(survey(4), null, 2));
