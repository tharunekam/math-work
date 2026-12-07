// Independent reconstruction by the W122/descent reviewer; standard Node.js.
function verifyIndependent(){
function elementary(weights) {
  const result=[1n];
  for(const weight of weights) {
    result.push(0n);
    for(let k=result.length-1;k>0;k--) result[k]+=result[k-1]*weight;
  }
  return result;
}
let fixtures=0,comparisons=0;
for(let mask=1;mask<1<<12;mask++) {
  const xs=[];
  for(let i=0;i<12;i++) if(mask>>i&1) xs.push(i+1);
  const a=xs.length,S=xs.reduce((x,y)=>x+y,0);
  for(let e=1;e<=xs[0];e++) {
    const D=S-a*e-a*(a-1)/2,t=Math.floor(D/a),r=D%a;
    const spread=Array.from({length:a},(_,i)=>e+i+(i===a-1?D:0));
    const balanced=Array.from({length:a},(_,i)=>e+i+t+(i>=a-r?1:0));
    const N=Math.max(...spread,...balanced,...xs);
    for(const inverse of [false,true]) {
      const powers=v=>v.map(x=>1n<<BigInt(inverse?N-x:x));
      const low=elementary(powers(balanced));
      const middle=elementary(powers(xs));
      const high=elementary(powers(spread));
      for(let k=0;k<=a;k++) {
        if(low[k]>middle[k]||middle[k]>high[k]) throw Error('extremum '+JSON.stringify({xs,e,k,inverse}));
        comparisons++;
      }
    }
    fixtures++;
  }
}
return {largestExponent:12,subsets:4095,fixtures,comparisons};
}
if(typeof module!=="undefined"){module.exports={verifyIndependent};if(require.main===module)console.log(JSON.stringify(verifyIndependent(),null,2));}
