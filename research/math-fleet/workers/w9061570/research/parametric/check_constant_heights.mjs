export function checkConstantHeights(prefixLimit, denominatorLimit) {
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return Math.abs(a);};
  let checked=0, negativeConstants=0, unitInputs=0, productEqualities=0;
  for(let P=1;P<=prefixLimit;P++)for(let a=-denominatorLimit;a<=denominatorLimit;a++){
    if(a===0)continue;
    for(let b=1;b<=denominatorLimit;b++){
      if(gcd(a,b)!==1)continue;
      const v=P*a-10*b;
      if(v===0)continue;
      const g=gcd(b,v), z=Math.sign(v)*b/g, d=Math.abs(v)/g;
      if(P*a*z!==b*(10*z+d) || P>(10+d)*b || P>11*d*b)throw Error("height failure");
      if((P*a*z)%1!==0||gcd(z,d)!==1)throw Error("normalization failure");
      checked++;
      if(a<0||z<0)negativeConstants++;
      if([a,b,z,d].every(x=>gcd(Math.abs(x),10)===1))unitInputs++;
      if(P===(10+d)*b)productEqualities++;
    }
  }
  return {prefixLimit,denominatorLimit,checked,negativeConstants,unitInputs,productEqualities};
}

const result = checkConstantHeights(600, 50);
if (result.checked !== 1856265 || result.negativeConstants !== 966558 || result.unitInputs !== 163680 || result.productEqualities !== 2184) throw Error("fixture mismatch");
console.log(JSON.stringify(result));
