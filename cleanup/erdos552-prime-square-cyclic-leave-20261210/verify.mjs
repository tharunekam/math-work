function verify(){
 const stats={stepSets:0,noFullFiber:0,unitContaining:0,primitivePairs:0,crossConductor:0,stabilizers:0,pairInjective:0,weightedIndependentSets:0,actualGraphs:0,actualVertices:0,arithmeticBands:0,progressionPrimes:0};
 const ok=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 let seed=20261210; const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 function checkSteps(p,S){
  stats.stepSets++;let n=p*p,counts=Array(p).fill(0),set=new Set(S);
  for(const x of S)counts[x%p]++;
  if(counts.includes(p))return;
  stats.noFullFiber++;
  if(!S.some(x=>x%p))return;
  stats.unitContaining++;
  let units=Array.from({length:n-1},(_,i)=>i+1).filter(x=>x%p);
  let H=units.filter(u=>S.every(x=>set.has(u*x%n)));
  ok(H.length%2===0&&gcd(H.length,p)===1&&S.length%H.length===0&&(p-1)%H.length===0,"stabilizer");
  stats.stabilizers++;
  function sig(j){let a=Array(n).fill(0);for(let x of S)a[j*x%n]++;
   let v=[];for(let r=0;r<p;r++)for(let t=0;t<p-1;t++)v.push(a[r+t*p]-a[r+(p-1)*p]);return v.join(",")}
  let one=sig(1);
  for(let u of units){ok((sig(u)===one)===H.includes(u),"primitive collision");stats.primitivePairs++}
  for(let j=1;j<p;j++){ok(sig(j*p)!==one,"cross conductor");stats.crossConductor++}
  if(H.length===2){let m=new Set(units.map(sig));ok(m.size===units.length/2,"pair injective");stats.pairInjective++}
 }
 for(let p of [3,5,7,11]){
  let n=p*p,m=(n-1)/2,rounds=p<=5?2**m:1200;
  for(let mask=0;mask<rounds;mask++){
   let S=[];for(let x=1;x<=m;x++){
    let use=p<=5?((mask>>>(x-1))&1)!==0:(rng()%101)<(mask%101);
    if(use)S.push(x,n-x)
   }checkSteps(p,S)
  }
 }
 for(let p of [5,7,9,11,13]){
  for(let mask=0;mask<(1<<p);mask++){
   let s=Array.from({length:p},(_,i)=>i).filter(i=>mask>>i&1);
   if(s.some(i=>mask>>((i+1)%p)&1))continue;
   let t=Array(p).fill(0);
   function rec(j){if(j===s.length){let E=0,L=0,q=0;for(let i=0;i<p;i++){if(t[i]){E+=(t[i]-2)**2;if(t[(i+2)%p])q++}L+=t[i]*t[(i+2)%p]}ok(q>=3*s.length-p,"gap");ok(L>=4*(3*s.length-p)-4*E,"weighted gap");stats.weightedIndependentSets++;return}
    for(let a=1;a<=3;a++){t[s[j]]=a;rec(j+1)}t[s[j]]=0;
   }rec(0)
  }
 }
 // Genuine C4-free circulants: cycles and disjoint p-cycles, with multiple labelings.
 for(let p of [3,5,7,11,13,17]){
  let n=p*p;
  for(let step=1;step<=Math.floor(n/2);step++){
   let nb=Array.from({length:n},(_,x)=>[(x+step)%n,(x-step+n)%n]);
   let S=[];for(let y=1;y<n;y++)if(!nb[0].some(z=>nb[y].includes(z)))S.push(y);
   let full=Array.from({length:p-1},(_,i)=>i+1).find(a=>Array.from({length:p},(_,j)=>a+j*p).every(x=>S.includes(x)));
   stats.actualGraphs++;
   if(full===undefined)continue;
   let E=0,D=0,L=0,Q=0;
   for(let x=0;x<n;x++){let t=Array(p).fill(0);for(let y of nb[x])t[(y%p)*Array.from({length:p-1},(_,i)=>i+1).find(j=>j*full%p===1)%p]++;
    let s=t.filter(a=>a>0).length;ok(t.every((a,i)=>a===0||t[(i+1)%p]===0),"actual support independence");
    E+=t.reduce((v,a)=>v+(a?(a-2)**2:0),0);D+=(p-1)/2-s;L+=t.reduce((v,a,i)=>v+a*t[(i+2)%p],0);Q+=t.reduce((v,a)=>v+a*a,0);stats.actualVertices++;
   }
   let h=p-2;ok(Q<=n*(2+p-1)&&E+4*D<=3*n*(h-1)&&L<=p*n&&L>=n*(2*p-6-12*(h-1)),"actual aggregate")
  }
 }
 const primes=[];for(let p=3;p<=30000;p+=2){let yes=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){yes=false;break}if(yes)primes.push(p)}
 for(let c=1;c<=100;c++){let h=c%2?c+2:c+1;for(let p of primes){if(p<=12*(h-1)+6)continue;let k=p-h,d=p*p-1-k*(k-1);ok(k%2===0&&(k+c+1)**2<=p*p&&p*p<(k+c+3)**2,"band");stats.arithmeticBands++;
  if((p+1)%(2*h*(h-1))===0){ok(gcd(d,p-1)===2,"progression gcd");stats.progressionPrimes++}
 }}
 return stats
}
console.log(JSON.stringify(verify(),null,2));
