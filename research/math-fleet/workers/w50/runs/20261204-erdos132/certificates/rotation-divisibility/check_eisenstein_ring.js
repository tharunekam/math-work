function replayRingCriterion() {
  // Coordinates represent a+b*w, w^2+w+1=0, with the ordinary complex norm.
  const points=[];
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)
    if(Math.max(Math.abs(a),Math.abs(b),Math.abs(a-b))<=2)points.push([a,b]);
  const length=(a,b)=>a*a-a*b+b*b;
  const key=(a,b)=>{
    let best='';
    for(let k=0;k<6;k++){const h=String(a+8)+','+String(b+8);if(!k||h<best)best=h;
      [a,b]=[a-b,a];} // multiply by 1+w (a unit of order 6)
    return best;
  };
  const labels=[], edge=Array.from({length:points.length},()=>[]), ids=new Map();
  for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
    const a=points[i][0]-points[j][0],b=points[i][1]-points[j][1];
    const orbit=key(a,b);if(!ids.has(orbit)){ids.set(orbit,labels.length);labels.push([a,b,length(a,b)]);}
    edge[i][j]=ids.get(orbit);
  }
  const divisible=labels.map(([a,b,N])=>labels.map(([c,d])=>
    ((a-b)*c+b*d)%N===0&&(a*d-b*c)%N===0));
  const pointRuns=Array.from({length:points.length+1},()=>({configurations:0,admissible:0,minRare:null}));
  const weights=Array(labels.length).fill(0), chosen=[];
  let tested=0,admissible=0,principalMaxima=0,oneRareFour=0;
  function check(){
    const n=chosen.length;if(n<4)return;
    tested++;pointRuns[n].configurations++;
    const seen=new Map();
    for(let r=0;r<labels.length;r++)if(weights[r]){
      const d=labels[r][2];if(seen.has(d))return;seen.set(d,r);
    }
    admissible++;const rec=pointRuns[n];rec.admissible++;
    const rare=[...seen.values()].filter(r=>weights[r]<=n).length;
    rec.minRare=rec.minRare===null?rare:Math.min(rec.minRare,rare);
    if(n>=5&&rare<2)throw Error('bisector criterion');
    if(n===4&&rare===1)oneRareFour++;
    for(const r of seen.values()){
      let top=-1;
      for(const k of seen.values())if(divisible[r][k]&&(top<0||labels[k][2]>labels[top][2]))top=k;
      if(top<0||weights[top]>n)throw Error('principal rare multiple');
      principalMaxima++;
    }
  }
  function enumerate(start){
    check();
    for(let i=start;i<points.length;i++){
      for(const j of chosen)weights[edge[i][j]]++;
      chosen.push(i);enumerate(i+1);chosen.pop();
      for(const j of chosen)weights[edge[i][j]]--;
    }
  }
  enumerate(0);
  return {method:'exact Eisenstein integer arithmetic over all subsets of a radius-two hexagonal patch',
    patchSites:points.length,tested,admissible,principalMaxima,oneRareFour,bySize:pointRuns};
}
console.log(JSON.stringify(replayRingCriterion(),null,2));
