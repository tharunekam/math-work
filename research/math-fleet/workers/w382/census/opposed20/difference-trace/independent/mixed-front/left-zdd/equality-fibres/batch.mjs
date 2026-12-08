export function runFibres(words,weight,choose,cap,fibre,progress){
  const work={},pairs=[],hist={};let checked=0,nonempty=0;
  for(let i=0;i<words.length;i++){const w=words[i];if(!choose(w,i))continue;
    const r=fibre(w,weight,cap);checked++;if(r.right.length)nonempty++;
    hist[r.right.length]=(hist[r.right.length]||0)+1;for(const v of r.right)pairs.push([w,v]);
    for(const [k,v] of Object.entries(r.work))work[k]=(work[k]||0)+v;
    if(!(checked%2500))progress?.({checked,boards:pairs.length,ordinal:i});
  }
  return {physical_left:words.length,checked,nonempty,pairs,hist,work};
}