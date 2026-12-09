'use strict';
function scan() {
  let tests=0;
  const cases=[];
  for(let k=1;k<=18;k++){
    const wanted=2**(k-1)*(1+2**(-Math.floor(k/2)));
    for(let neg=0;neg<=k;neg++){
      let mass=[1,0,0,0];
      for(let i=0;i<k;i++){const sign=i<neg?3:1;mass=mass.map((v,r)=>v+mass[(r-sign+4)%4]);}
      const maximum=Math.max(mass[0],mass[2])+Math.max(mass[1],mass[3]);
      if(maximum!==wanted)throw Error('rank-one conditional factor '+[k,neg,mass]);
      tests++;
    }
    cases.push([k,wanted,2**k]);
  }
  return {tested_signed_binomial_tables:tests,maximum_counts:cases};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(scan(),null,2));
