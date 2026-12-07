function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function squareClassDivisors(K,A,B,lo,hi){
 const pr=primeList(Math.max(131000,hi));const mods=[19,37,73,109,127,163,181];
 const powers=mods.map(p=>new Set(Array.from({length:p},(_,i)=>Number(BigInt(i)**9n%BigInt(p)))));
 function factor(n){
  const out=[];for(const p of pr){if(p*p>n)break;if(n%p)continue;let v=0;do{n/=p;v++;}while(n%p===0);out.push([p,v]);}
  if(n>1)out.push([n,1]);return out;
 }
 const base=factor(Number(B));
 if(BigInt(Number(B))!==B)throw Error("inexact denominator");
 const out={class:K,min_t_denominator:lo,max_t_denominator:hi,ordered_small_factors:0,ninth_power_candidates:0,solutions:[]};
 for(let n=lo;n<=hi;n++){
  const N=BigInt(n),J=B*N**9n,G=3n*J**2n,fac=new Map();
  for(const [p,k] of base)fac.set(p,2*k);
  fac.set(3,(fac.get(3)||0)+1);
  for(const [p,k] of factor(n))fac.set(p,(fac.get(p)||0)+18*k);
  const choices=[];
  for(const [p,k] of fac){const P=BigInt(p);let m=2n*A,ord=0;while(m%P===0n){m/=P;ord++;}
   const ex=n%p===0&&k>2*ord?[ord,k-ord]:Array.from({length:k+1},(_,j)=>j);
   choices.push(ex.map(v=>P**BigInt(v))); }
  choices.sort((x,y)=>x.length-y.length);
  function visit(i,L){
   if(L*L>G)return;
   if(i<choices.length){for(const d of choices[i])visit(i+1,L*d);return;}
   out.ordered_small_factors++;const twiceU=L+G/L;
   if(twiceU%(2n*A))return;const m9=twiceU/(2n*A);
   for(let j=0;j<mods.length;j++)if(!powers[j].has(Number(m9%BigInt(mods[j]))))return;
   out.ninth_power_candidates++;const m=rootFloor(m9,9);if(m**9n!==m9||gcdBig(m,N)!==1n)return;
   const U=A*m9,V=U-L;
   if(V*V+3n*J*J!==U*U)throw Error("factor recovery");
   out.solutions.push([n,String(m),String(V),String(J)]);
  }
  visit(0,1n);
 }
 return out;
}
const classes=[{"m":"5208","c":"58375353","A":"677871849430349497757922996353315091993","B":"868","mMaxN1":"0"},{"m":"342","c":"222235993","A":"1084181482799253117103784582095901326326386","B":"57","mMaxN1":"0"},{"m":"33779870936","c":"1","A":"9","B":"16889935468","mMaxN1":"153"}];
console.log(JSON.stringify(classes.map(k=>squareClassDivisors(k.m,BigInt(k.A),BigInt(k.B),1,10000)),null,2));
