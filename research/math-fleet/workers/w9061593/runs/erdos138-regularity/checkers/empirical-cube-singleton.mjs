// Exact raw cyclic cube vs empirical red/blue mass for every host coloring tested.
let tested=0,cubes=0,balanced=0,singletons=0;
const pow=(a,n)=>a**BigInt(n);
for(const [M,p] of [[1,3],[2,5],[3,7],[4,11],[5,11],[6,13]]){
 for(let mask=0;mask<1<<M;mask++){
  const A=Array.from({length:M},(_,i)=>(mask>>i)&1),red=A.reduce((a,b)=>a+b,0);
  const f=Array.from({length:p},(_,x)=>x>0&&x<=M?BigInt(M*A[x-1]-red):0n);
  const abs=f.reduce((a,v)=>a+(v<0n?-v:v),0n);
  if(abs!==BigInt(2*red*(M-red)))throw Error('empirical mass');balanced++;
  for(let s=1;s<=(M<5?4:3);s++){
   let mass=0n;
   function sample(h){if(h.length<s){for(let v=0;v<p;v++)sample([...h,v]);return;}
    for(let x=0;x<p;x++){let prod=1n;for(let S=0;S<1<<s&&prod!==0n;S++){
      let y=x;for(let j=0;j<s;j++)if((S>>j)&1)y+=h[j];prod*=f[y%p];}
     mass+=prod;cubes++;}}
   sample([]);
   if(mass>pow(BigInt(p),s)*abs*pow(BigInt(M),(1<<s)-1))throw Error('endpoint cap');
   if(mass>0n){if(!A.includes(1)||BigInt(M-red)===0n)throw Error('red singleton');singletons++;}
   tested++;
  }
 }
}
console.log(JSON.stringify({tested,cubes,balanced,singletons}));