// Check that the actual difference set is a subgroup and that its regular
// polygon has the same chords as the original noncentral sites.
export function stable(limit=21) {
 let tested=0,qualified=0,withCenter=0,holes=0,maxHoles=0;
 for(let t=3;t<=limit;t++){
  const all=2**t-1;
  function card(x){let c=0;while(x){x&=x-1;c++;}return c;}
  for(let S=1;S<=all;S+=2){
   const h=card(S),H=[0],ds=Array(1+Math.floor(t/2)).fill(0);let difference=1;
   for(let d=1;2*d<=t;d++){const m=card(S&(((S<<d)&all)|(S>>>(t-d))));ds[d]=m/(2*d===t?2:1);if(m){difference|=(1<<d)|(1<<(t-d));H.push(d);}}
   const count=card(difference);
   for(const hasCenter of [0,1]){
    const n=h+hasCenter;let R=0;for(let d=1;2*d<=t;d++){const m=ds[d]+(hasCenter&&6*d===t?h:0);if(m>0&&m<=n)R++;}
    if(hasCenter&&t%6!==0)R++;
    tested++;if(4*R+6>=3*(n-1))continue;
    qualified++;if(hasCenter)withCenter++;
    if(n-1>count||count>2*R+3||t%count!==0)throw Error('regular order bound');
    let P=0;for(let j=0;j<t;j+=t/count)P|=1<<j;
    if(P!==difference||(S&~P)!==0)throw Error('angular containment');
    for(let d=1;2*d<=t;d++)if(Boolean(ds[d])!==Boolean(P&(1<<d)))throw Error('spectral equality');
    const missing=card(P&~S);if(missing!==count-h)throw Error('missing vertices');
    const k=Math.max(0,R-Math.floor(n/2));
    if(4*k+9<n&&missing>2*k+4)throw Error('stability radius');
    holes+=missing;maxHoles=Math.max(maxHoles,missing);
   }
  }
 }
 return {angular_orders_through:limit,tested,passing_strict_three_quarters:qualified,qualified_with_center:withCenter,total_missing:holes,largest_number_missing:maxHoles};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_circle_stability.mjs'))console.log(JSON.stringify(stable(),null,2));
