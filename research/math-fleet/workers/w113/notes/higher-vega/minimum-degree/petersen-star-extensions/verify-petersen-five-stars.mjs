function verifyPetersenStars(){
 const K=Array.from({length:5},(_,i)=>i),E=K.flatMap(i=>K.filter(j=>j<i).map(j=>[j,i])),edge=(i,j)=>E[i].every(v=>!E[j].includes(v));
 const ck=(t,m)=>{if(!t)throw Error(m);};let pol=0;
 for(const h of K){const outside=E.map((_,i)=>i).filter(i=>!E[i].includes(h)),star=E.map((_,i)=>i).filter(i=>E[i].includes(h));
 ck(outside.length===6&&star.length===4,'incorrect K5 partition');
 ck(outside.every(i=>outside.filter(j=>edge(i,j)).length===1)&&star.every(i=>star.every(j=>!edge(i,j))),'incorrect matching or star');
 for(const j of K)if(j!==h)ck(star.filter(i=>E[i].includes(j)).length===1,'wrong price between an outside star and the chosen core star');pol++;}
 const masks=Array.from({length:1024},(_,m)=>m),bits=m=>{let k=0;for(;m;m&=m-1)k++;return k;};
 const cut=m=>E.reduce((s,_,i)=>s+E.filter((v,j)=>j<i&&(m>>i&1)&&(m>>j&1)&&edge(i,j)).length,0);
 ck(Math.min(...masks.filter(m=>bits(m)===5).map(cut))===2,'balanced Petersen equality');
 // With total star mass t, the two formulas are (2-t-t²)/100 and (1+3t−4t²)/100. The latter is at most 1/64.
 ck(64*25===100*16&&[0,1,2].every(t=>16*(1+3*t-4*t*t)===25-(8*t-3)**2),'maximum of the second quadratic');
 return {coreSites:10,externalStarSites:5,distinguishedChoices:pol,switchMass:[1,4],smallStarBound:'(2-t-t^2)/100',largeStarBound:'1/64',independentAbove:[1,2]};
}
console.log(JSON.stringify(verifyPetersenStars()));
