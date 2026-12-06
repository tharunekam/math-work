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

function gcd(x,y) { return y===0 ? x : gcd(y,x%y); }
function strip(x,p) { while (x%p===0) x/=p; return x; }
let sumFibres=0,differenceFibres=0,exceptionalFibres=0,fullMatches=0,orderedPairs=0;
for (const q of [2,3,5,7,11,13,17,19,23,29]) {
  const R=q*q+q+1;
  const P=[0,...generator(q).map(e=>e%R)];
  for (let A=1; A<=14; A++) for (let B=1; B<=14; B++) {
    const a=strip(A,q), b=strip(B,q);
    const plus=new Uint32Array(R), minus=new Uint32Array(R);
    for (const x of P) for (const y of P) {
      plus[(A*x+B*y)%R]++;
      minus[(A*x-B*y+R*B)%R]++;
      orderedPairs++;
    }
    const L=new Set(P.map(x=>(x*(A/a))%R));
    const W=P.map(y=>(y*(B/b))%R);
    const expected=new Uint32Array(R);
    if (a===b) {
      for (let r=0;r<R;r++) {
        let count=0;
        for (const y of W) if (L.has((y+r)%R)) count++;
        insist(count===0||count===1||count===q+1,"ordinary line intersection");
        expected[(a*r)%R]+=count;
        if(count===q+1)fullMatches++;
      }
    }
    for (let c=0;c<R;c++) {
      insist(plus[c]<=2*a*b,"sum bound"); sumFibres++;
      if(a!==b) { insist(minus[c]<=a*b,"difference bound"); differenceFibres++; }
      else { insist(expected[c]===minus[c],"scalar-root description"); exceptionalFibres++; }
    }
  }
}
console.log(JSON.stringify({sumFibres,differenceFibres,exceptionalFibres,fullMatches,orderedPairs}));
