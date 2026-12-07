function checkSharpReciprocalTail(limit=16){
 let checked=0,equalities=0,hash=1469598103934665603n;
 const MASK=(1n<<64n)-1n;
 for(let mask=1;mask<(1<<limit);mask++){
  const x=[];for(let i=0;i<limit;i++)if(mask&(1<<i))x.push(i+1);
  const a=x.length,sum=x.reduce((u,v)=>u+v,0),base=a*(a+1)/2,D=sum-base,L=a+D;
  let actual=0n;for(const e of x)actual+=1n<<BigInt(L-e);
  let bound=1n;for(let i=1;i<a;i++)bound+=1n<<BigInt(L-i);
  if(actual>bound)throw Error("counterexample "+mask);
  const expected=x.slice(0,-1).every((e,i)=>e===i+1);
  if((actual===bound)!==expected)throw Error("equality case "+mask);
  checked++;equalities+=Number(actual===bound);
  hash=((hash^BigInt(mask))*1099511628211n)&MASK;
  hash=((hash^(bound-actual))*1099511628211n)&MASK;
 }
 return {limit,checked,equalities,failures:0,digest:hash.toString()};
}
function checkGeometricAndTaylor(){
 const fact=[1n];for(let i=1;i<=10;i++)fact.push(fact[i-1]*BigInt(i));
 const D=256n, powers=[1n];for(let i=1;i<=12;i++)powers.push(powers[i-1]*D);
 const elem=xs=>{const a=[1n];for(const x of xs){a.push(0n);for(let i=a.length-1;i;i--)a[i]+=a[i-1]*x;}return a;};
 const norm=(a,q)=>a.reduce((s,x,i)=>s+x*fact[q-i]*powers[q-i],0n);
 let geometric=0;
 for(let mask=1;mask<65536;mask++){
  const a=[1n];for(let e=1;e<=16;e++)if(mask&(1<<(e-1))){
   a.push(0n);const w=1n<<BigInt(16-e);for(let i=a.length-1;i;i--)a[i]+=a[i-1]*w;
  }
  for(let j=1;j<a.length;j++){
   const bound=4n<<BigInt(16*j-j*(j+1)/2);
   if(a[j]>=bound)throw Error("geometric "+mask+","+j);geometric++;
  }
 }
 let taylor=0,oneSlot=0;
 for(let code=0;code<6561;code++){
  let z=code;const p=[],f=[];
  for(let e=1;e<=8;e++){const digit=z%3;z=Math.floor(z/3);if(digit===1)p.push(1n<<BigInt(8-e));if(digit===2)f.push(1n<<BigInt(8-e));}
  if(!f.length)continue;
  const ep=elem(p),all=elem(p.concat(f)),u=f.reduce((a,b)=>a+b,0n),n=p.length+f.length;
  for(const q of [Math.max(2,n),Math.max(2,n)+2]){
   const common=fact[q]*powers[q];
   const delta=norm(all,q)-norm(ep,q);
   let slope=0n;for(let i=0;i<ep.length;i++)slope+=ep[i]*fact[q-i-1]*powers[q-i];
   if(slope*BigInt(q)>=2n*common)throw Error("derivative "+code+","+q);
   const remainder=delta*D-slope*u;
   if(remainder<0n||remainder*D*BigInt(q*q)>4n*u*u*common)throw Error("Taylor "+code+","+q);
   if(f.length===1){if(remainder!==0n)throw Error("one slot");oneSlot++;}
   taylor++;
  }
 }
 return{geometricInequalities:geometric,taylorInequalities:taylor,exactOneSlotCases:oneSlot,failures:0};
}
function verifyAllTailBounds(){return{reciprocal:checkSharpReciprocalTail(16),analytic:checkGeometricAndTaylor()};}
if(typeof module!=="undefined"){module.exports={verifyAllTailBounds};if(require.main===module)console.log(JSON.stringify(verifyAllTailBounds(),null,2));}
