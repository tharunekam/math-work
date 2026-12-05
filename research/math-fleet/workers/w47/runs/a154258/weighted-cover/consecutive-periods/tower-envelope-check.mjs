// Rational replay of the tower envelope, fixed-phase constants, and the divisor count.
const gcd=(x,y)=> y===0n?x:gcd(y,x%y);
function reduce(n,d) {const g=gcd(n,d); return [n/g,d/g];}
const add=([a,b],[c,d])=>reduce(a*d+b*c,b*d);
const times=([a,b],[c,d])=>reduce(a*c,b*d);
const less=([a,b],[c,d])=>a*d<b*c;
const itGeo=h=>times([160n,1024n],add([1n,1296n],[7n,60n*h]));
const show=a=>a.map(String).join('/');
function check() {
 const geo=times([160n,1024n],add([1n,1296n],[1n,54n]));
 const characteristic=reduce(192n,1n<<18n);
 const loss=add(geo,characteristic);
 if(!less(loss,[4n,1000n]))throw Error("extra contribution");
 const dyadic=[47276155275429431n,1n<<60n], ternary=[74343347578178382962n,1n<<72n], five=[50473548401204880458n,1n<<72n];
 if(!less([4n,128n],dyadic)||!less([2n,243n],ternary)||!less([2n,625n],five)||!less([2n,49n],[819n,10000n]))throw Error("leaf threshold");
 if(15915n**3n*121n**4n<=864n*10n**18n)throw Error("eleven cube");
 const eleven=add(add([818758n,1000000n],[-2n,121n]),add([15915n,1000000n],[1n,1n<<72n]));
 if(!less(eleven,[9n,11n]))throw Error("eleven leaf");
 const oddExtra=add(itGeo(2n),characteristic);
 const ternaryExtra=add(times([160n,1024n],add([1n,1296n],[7n,90n])),characteristic);
 if(!less(add(oddExtra,[1n,2000n]),five)||!less(add(ternaryExtra,[1n,2000n]),ternary))throw Error("iterated-log allowance");
 const ds=[];
 for(let a=0;a<=6;a++)for(let b=0;b<=4;b++)for(let c=0;c<=3;c++)for(let e=0;e<=1;e++){
  const odd=[b,c,e].filter(i=>i>0).length;
  if(odd>=2||(a>=2&&odd>0))ds.push(2**a*3**b*5**c*7**e);
 }
 ds.sort((x,y)=>x-y);
 if(ds.length!==257||ds.at(-1)!==4536000)throw Error("divisors");
 return {geometric_upper:show(geo),iterated_q5_or_larger_upper:show(oddExtra),iterated_q3_upper:show(ternaryExtra),characteristic_upper:show(characteristic),extra_total_upper:show(loss),eleven_corrected_upper:show(eleven),count:ds.length,solitary_normalized_periods:ds};
}
console.log(JSON.stringify(check(),null,2));
