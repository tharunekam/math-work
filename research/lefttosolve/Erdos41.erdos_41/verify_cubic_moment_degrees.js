'use strict';
function check(limit) {
  const examples=[];
  for(let e=1;e<=limit;e++){
    const divisors=[];
    for(let d=1;d<=e;d++) if(e%d===0)divisors.push(d);
    const m=divisors.find(d=>d%3===2);
    const prediction=m?(m===e && m!==2?[1,6]:[m,6*m-1]):[e,6*e+(e%3===0?3:1)];
    let best=[1,1];
    for(let s=1;s<=e;s++){
      const square=Math.min(...divisors.map(d=>(2*Math.ceil(s/d)-1)*d));
      const rankNumerator=Math.max(e,3*(s-1));
      const den=3*(e+square)+rankNumerator;
      if(rankNumerator*best[1]<best[0]*den)best=[rankNumerator,den];
    }
    if(best[0]*prediction[1]!==best[1]*prediction[0])throw Error('upper '+e);
    if(m && m>=5 && m!==e){
      const d=e/m,k=(m+1)/3;
      for(let j=k;j<m;j++)for(let r=1;r<=d;r++){
        const D=Math.min(e,2*j*d+Math.min(d,2*r-1));
        const t=j*d+r-1;
        if((5*m-1)*t<m*(e+D))throw Error('lower '+e);
      }
    }
    if([1,2,3,5,7,9,11,15,21,25,49,77].includes(e))examples.push({e,price:prediction});
  }
  return {fieldDegrees:limit,successful:true,examples};
}
if(typeof require!=='undefined' && require.main===module)console.log(JSON.stringify(check(800),null,2));
