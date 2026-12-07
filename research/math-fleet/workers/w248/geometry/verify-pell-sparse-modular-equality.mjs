const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+11n*a[1]*b[1]];
const scale=(a,k)=>[a[0]*k,a[1]*k],conj=a=>[a[0]+11n*a[1],-a[1]];
const zero=[0n,0n],one=[1n,0n],unit=[0n,1n];
function power(e){let x=e<0?conj(unit):unit,r=one;for(let k=Math.abs(e);k;k=Math.floor(k/2)){if(k%2)r=mul(r,x);x=mul(x,x);}return r;}
const value=t=>t.reduce((s,[a,e])=>add(s,mul(a,power(e))),zero);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function fold(terms,j,a,f,c,extraDenominator=1n){
 const ac=conj(a),norm=mul(a,ac)[0],sgn=norm<0n?-1n:1n,D=norm*sgn;
 const n0=add(mul(a,power(j)),mul(ac,power(-j)));
 if(n0[1]!==0n||n0[0]%f!==0n)throw Error('nonintegral level');
 const n=n0[0]/f+c;if(n<=0n)throw Error('positive level required');
 let R=terms,Q=zero,d=1n,rounds=0;
 while(R.some(([,e])=>Math.abs(e)>j)){
   const next=[];Q=scale(Q,D);d*=D;rounds++;
   for(const [b,e] of R){
     if(Math.abs(e)<=j){next.push([scale(b,D),e]);continue;}
     const step=e>0?j:-j,other=e>0?ac:a;
     const top=scale(mul(b,other),sgn*f),bottom=scale(mul(b,mul(other,other)),-sgn);
     Q=add(Q,mul(top,power(e-step)));
     if(c!==0n)next.push([scale(top,-c),e-step]);
     next.push([bottom,e-2*step]);
   }
   R=next;
 }
 const r=value(R),F=value(terms);
 if(!eq(scale(F,d),add(scale(Q,n),r)))throw Error('folded identity failed');
 if(F.some(z=>z%extraDenominator!==0n))throw Error('invalid original denominator');
 const direct=F.every(z=>(z/extraDenominator)%n===0n);
 const remainder=r.every(z=>z%n===0n);
 const folded=remainder&&Q.every((z,i)=>(z+r[i]/n)%(d*extraDenominator)===0n);
 if(direct!==folded)throw Error('divisibility mismatch');
 return {direct,rounds,denominatorWasEssential:remainder&&!folded};
}
function verifyModularFolding(){
 let random=908173;const rand=n=>{random=(Math.imul(random,1664525)+1013904223)>>>0;return random%n;};
 let tests=0,yes=0,denominatorNecessary=0,maxRounds=0;
 for(let j=1;j<=57;j++)for(const [a,f,c] of [[[-8n,5n],39n,0n],[[1n,0n],1n,3n],[[2n,0n],2n,0n]]){
   const normLevel=(add(mul(a,power(j)),mul(conj(a),power(-j))))[0]/f+c;
   for(let i=0;i<24;i++){
     const E=Array.from({length:3},()=>[[BigInt(rand(11)-5),BigInt(rand(9)-4)],rand(14*j+1)-7*j]);
     let terms=E;
     if(i%3===0){
       terms=[];for(const [b,e] of E)terms.push([mul(b,a),e+j],[mul(b,conj(a)),e-j],[scale(b,f*c),e]);
     }else if(i%3===1)terms=[...E,[scale(value(E),-1n),0],[one,9*j],[scale(power(9*j),-1n),0]];
     const denominator=i%5===0?3n:1n;
     const z=fold(terms.map(([b,e])=>[scale(b,denominator),e]),j,a,f,c,denominator);
     tests++;yes+=Number(z.direct);denominatorNecessary+=Number(z.denominatorWasEssential);maxRounds=Math.max(maxRounds,z.rounds);
   }
   if(normLevel%13n===0n&&a[1]===5n){
     const z=fold([[one,3*j],[scale(power(3*j),-1n),0],[[normLevel/13n,0n],0]],j,a,f,c);
     tests++;yes+=Number(z.direct);denominatorNecessary+=Number(z.denominatorWasEssential);maxRounds=Math.max(maxRounds,z.rounds);
   }
 }
 if(!denominatorNecessary)throw Error('missing nonunit denominator test');
 return {tests,divisible:yes,denominatorNecessary,maxRounds};
}

const result=verifyModularFolding();if(JSON.stringify(result)!=="{\"tests\":4109,\"divisible\":2736,\"denominatorNecessary\":13,\"maxRounds\":8}")throw Error('audit totals changed');console.log(JSON.stringify(result));
