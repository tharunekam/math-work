// Exact Gaussian-integer component tests for signed physical phases.
function check(){
  let cases=0,signChoices=0,strict=0,mixed=0;
  for(let p=3;p<=7;p++)for(let d=1;d<=4;d++)for(let seed=0;seed<24;seed++)
    for(let kind=0;kind<2**d;kind++){
      let trueZ=0;const A=Array(2**d).fill(0),B=Array(2**d).fill(0);
      for(let x=0;x<p;x++){
        let prod=1; const phases=[];
        const weight=(x+3*seed)%5-2;
        for(let j=0;j<d;j++){const y=((seed+3*j+1)*x*x+(seed*j+1)*x+3*j+seed)%4;
          phases.push(y);const component=((kind>>j)&1)?[0,1,0,-1][y]:[1,0,-1,0][y];prod*=component;}
        trueZ+=weight*prod;
        for(let c=0;c<2**d;c++){let val=0;for(let j=0;j<d;j++)val+=((c>>j)&1)?-phases[j]:phases[j];
          val=(val%4+4)%4;A[c]+=weight*[1,0,-1,0][val];B[c]+=weight*[0,1,0,-1][val];}
      }
      const hi=Math.max(...A.map((v,i)=>v*v+B[i]*B[i]));
      if(hi<trueZ*trueZ)throw Error('selection');cases++;signChoices+=2**d;
      if(hi>trueZ*trueZ)strict++;if(kind!==0&&kind!==2**d-1)mixed++;
    }return {cases,signChoices,strict,mixed};}
console.log(JSON.stringify(check()));
