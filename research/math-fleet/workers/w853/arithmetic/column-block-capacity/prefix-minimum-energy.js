"use strict";
function minimumEnergy(placed) {
  const n=placed.length;
  const unused=new Set(Array.from({length:n-1},(_,i)=>i+1));
  const distances=[];
  let value=0;
  for(let d=1;d<n;d++) {
    const f=placed[d];
    if(f===0) distances.push(d);
    else {
      if(!unused.delete(f))throw Error("invalid partial distance labelling");
      value+=(d-f)**2;
    }
  }
  const labels=[...unused];
  for(let i=0;i<distances.length;i++) value+=(distances[i]-labels[i])**2;
  return value;
}
function certified(placed,table) {
  const row=table.find(r=>r.n===placed.length);
  if(!row||!Number.isInteger(row.finalThreshold)||row.finalThreshold<=0)throw Error("unavailable analytic energy bound");
  return minimumEnergy(placed)>=row.finalThreshold;
}
module.exports={minimumEnergy,certified};
