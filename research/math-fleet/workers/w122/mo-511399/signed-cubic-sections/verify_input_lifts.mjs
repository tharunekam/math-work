import { readFileSync } from "node:fs";

function exactRoot(n) {
  if(n<0n)throw Error("negative radicand");
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}
}
function isPrime(n){
 if(n<2)return false;
 for(let i=2;i*i<=n;i++)if(n%i===0)return false;
 return true;
}
function modularPower(a,n,p){
 let y=1n;a%=p;
 while(n){if(n&1n)y=y*a%p;a=a*a%p;n>>=1n}
 return y;
}
function directMark(f,i,x){
 let t=f===0?4n:47n,s=f===0?27n:274n;
 for(let j=0;j<i;j++)[t,s]=[1057n*t+184n*s+736n,6072n*t+1057n*s+4232n];
 let X=BigInt(x), b=12n*t+7n,c=12n*t*t+19n*t+8n;
 let mark=[t,4n*t+1n,(21n*t+13n-3n*s)/2n,(21n*t+13n+3n*s)/2n,
 (16n*t*t+20n*t+5n)*(144n*t*t*t+276n*t*t+157n*t+24n)].indexOf(X);
 const value=(1n+X)*(1n+b*X)*(1n+c*X), y=exactRoot(value);
 if(mark<0||y*y!==value||s*s!==33n*t*t+46n*t+17n)throw Error("bad known mark");
 return [t,s,y,mark+1];
}
function checkLift(rows){
 let out=[];
 for(const row of rows){
   const [T,S,Y,M]=directMark(row.f,row.j,row.x);
   let modulus=1n, usedQ=new Set(),cells=0;
   for(const [q,ps] of row.used){
     if(!isPrime(q)||usedQ.has(q)||2520%q===0)throw Error("not a new lifting prime");
     usedQ.add(q);let live=Array(q).fill(true);
     for(const integerPrime of ps){
       if(!isPrime(integerPrime)||integerPrime===3||integerPrime===11)throw Error("invalid modulus");
       const p=BigInt(integerPrime), mod=n=>(n%p+p)%p;
       let trPrev=2n,tr=2114n%p;
       for(let j=1;j<2520;j++)[trPrev,tr]=[tr,mod(2114n*tr-trPrev)];
       let a=(33n*T+23n)%p, b=(1057n*(33n*T+23n)+6072n*S)%p;
       for(let j=1;j<2520;j++)[a,b]=[b,mod(2114n*b-a)];
       let u=(33n*T+23n)%p,w=b, startU=u,startW=w;
       const inv=modularPower(33n,p-2n,p),X=BigInt(row.x)%p;
       for(let k=0;k<q;k++){
         if(live[k]){
           const t=mod((u-23n)*inv);
           const F=mod((1n+X)*(1n+(12n*t+7n)*X)*(1n+(12n*t*t+19n*t+8n)*X));
           live[k]=F===0n||modularPower(F,(p-1n)/2n,p)===1n;
         }
         [u,w]=[w,mod(tr*w-u)];
       }
       if(u!==startU||w!==startW)throw Error("failed complete period");
       cells++;
     }
     if(!live[0]||live.filter(Boolean).length!==1)throw Error("nonsingleton lift");
     modulus*=BigInt(q);
   }
   if(String(modulus)!==row.prod||modulus<=10n**255n)throw Error("small modulus");
   out.push({input:row.x,parameter:String(T),root:String(Y),mark:M,prime_lifts:usedQ.size,
             prime_checks:cells,modulus_digits:String(modulus).length});
 }
 return out;
}

const certificates = JSON.parse(readFileSync(new URL("./input-lifts-100m.json",import.meta.url),"utf8"));
console.log(JSON.stringify(checkLift(certificates),null,2));
