"use strict";
function insist(ok, message) { if (!ok) throw new Error(message); }
function generator(q){
  const V=q**3-1;
  for(let U=0;U<q;U++)for(let W=1;W<q;W++)for(let L=0;L<q;L++){
    let reducible=false;
    for(let x=0;x<q;x++)if((x**3-U*x*x-L*x-W)%q===0){reducible=true;break;}
    if(reducible)continue;
    let a=1,b=0,c=0,e=0,S=[];
    do{
      if(b===1&&c===0)S.push(e);
      [a,b,c]=[(W*c)%q,(a+L*c)%q,(b+U*c)%q];e++;
    }while(e<=V&&(a!==1||b!==0||c!==0));
    if(e===V){insist(S.length===q,"wrong logarithm count");return S;}
  }
  throw Error("no primitive cubic");
}
let tests = 0, ordinary = 0, frobenius = 0, attained = 0;
for (const q of [2,3,5,7,11,13,17,19,23,29]) {
  const period = q*q+q+1;
  const source = [0, ...generator(q).map(e => e % period)];
  const target = new Set(source);
  insist(target.size === q+1, "projective input multiplicity");
  for (let b=2; b<=18; b++) {
    let m=b;
    while (m % q === 0) m/=q;
    for (let shift=0; shift<period; shift++) {
      let count=0;
      for (const x of source) if (target.has((b*x+shift) % period)) count++;
      if (m===1) {
        insist(count===0 || count===1 || count===q+1, "Frobenius intersection");
        frobenius++;
      } else {
        insist(count<=m, "power incidence bound");
        ordinary++;
        if (count===m) attained++;
      }
      tests++;
    }
  }
}
console.log(JSON.stringify({tests,ordinary,frobenius,attained}));
