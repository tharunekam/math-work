function check(p) {
  const ang=2*Math.PI/p,x=Array.from({length:p},(_,j)=>Math.cos(ang*j)),y=Array.from({length:p},(_,j)=>Math.sin(ang*j));
  const maxima=Array.from({length:4},()=>Array(p+1).fill(-1));
  let assignments=0;
  function walk(j,re,im,n,skipped) {
    if(j===p) {
      if(skipped===-1){maxima[0][n]=Math.max(maxima[0][n],Math.hypot(re,im));assignments++}
      else for(const [i,t] of [[1,1/3],[2,1/2],[3,2/3]])for(const sg of [-1,1]) {
        maxima[i][n]=Math.max(maxima[i][n],Math.hypot(re+sg*t*x[skipped],im+sg*t*y[skipped]));assignments++;
      }
      return;
    }
    walk(j+1,re,im,n,skipped);
    walk(j+1,re+x[j],im+y[j],n+1,skipped);
    walk(j+1,re-x[j],im-y[j],n+1,skipped);
    if(skipped===-1)walk(j+1,re,im,n,j);
  }
  walk(0,0,0,0,-1);
  let maxError=0,verified=0;const examples=[];
  for(const [i,t] of [[0,0],[1,1/3],[2,1/2],[3,2/3]])for(let r=0;r+t<=p;r++){
    let re=0,im=0;for(let j=0;j<r;j++){re+=Math.cos(Math.PI*j/p);im+=Math.sin(Math.PI*j/p)}
    re+=t*Math.cos(Math.PI*r/p);im+=t*Math.sin(Math.PI*r/p);
    const predicted=Math.hypot(re,im),diff=Math.abs(maxima[i][r]-predicted);
    if(diff>2e-11)throw Error(JSON.stringify({p,r,t,actual:maxima[i][r],predicted}));
    maxError=Math.max(maxError,diff);verified++;
    if(i===2&&r===Math.floor(p/2))examples.push({mass:(r+t)/p,maximum:maxima[i][r]/p,predicted:predicted/p});
  }
  return {p,assignments,verified,maxError,examples};
}
const receipt=[3,5,7,11].map(check);
console.log(JSON.stringify({method:"Exhaust all signs, integer occupations, and one fractional point of mass 1/3, 1/2 or 2/3, using binary64 complex arithmetic. Every nonzero mode has the same maximum by permutation.",receipt},null,2));
