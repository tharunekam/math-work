'use strict';
// Enclose the two scalar Euler tests without alternating finite differences.
const unit=10n**24n;
const outputUnit=10n**12n;
function ceilPositive(a,b){return (a+b-1n)/b;}
function floorSigned(a,b){return a>=0n?a/b:-ceilPositive(-a,b);}
function ceilSigned(a,b){return -floorSigned(-a,b);}
function primesUpTo(limit){
 const composite=new Uint8Array(limit+1),primes=[];
 for(let p=2;p<=limit;p++){
  if(composite[p])continue;
  primes.push(p);
  if(p<=limit/p)for(let j=p*p;j<=limit;j+=p)composite[j]=1;
 }
 return primes;
}
function binomialRow(n){
 const row=[1n];
 for(let k=1;k<=n;k++)row.push(row[k-1]*BigInt(n-k+1)/BigInt(k));
 return row;
}
function powers(base,n){
 const result=[1n];
 for(let j=1;j<=n;j++)result.push(result[j-1]*base);
 return result;
}
function prefix(n,primes,P){
 const rows=Array.from({length:n+1},(_,j)=>binomialRow(j));
 let current=Array(n+1).fill(0n);current[n]=unit;
 for(const p of primes){
  if(p>P)break;
  const prime=BigInt(p),prev=prime-1n,next=Array(n+1).fill(0n);
  if(p<=n){
   const den=powers(prime,n+1),num=powers(prev,n);
   for(let j=0;j<=n;j++){
    const mass=current[j];if(!mass)continue;
    next[j]+=mass*prev/prime;
    for(let k=0;k<=j;k++)next[k]+=mass*rows[j][k]*num[k]/den[j+1];
   }
  }else{
   let noLoss=unit;
   for(let j=0;j<=n;j++){
    const mass=current[j];
    next[j]+=mass*prev/prime;
    let column=mass*noLoss/(unit*prime);
    next[j]+=column;
    for(let lost=1;column>0n&&lost<=j;lost++){
     column=column*BigInt(j-lost+1)/(BigInt(lost)*prev);
     next[j-lost]+=column;
    }
    noLoss=noLoss*prev/prime;
   }
  }
  current=next;
 }
 const missing=unit-current.reduce((a,b)=>a+b,0n);
 if(missing<0n)throw Error('prefix lower mass exceeded one');
 return {current,missing};
}
function derivativeBounds(n,k,root){
 // Degree-elevate each derivative into the Bernstein basis of degree 3n.
 const m=3*n,base=binomialRow(n-1),extra=binomialRow(m-n+1),den=binomialRow(m);
 const factor=BigInt(n*(n+1)),abs=a=>a<0n?-a:a;
 let A=0n,B=0n;
 for(let i=0;i<=m;i++){
  const coef=r=>r<0||r>=n||i-r<0||i-r>=extra.length?0n:base[r]*extra[i-r];
  const l=coef(k-1),c=coef(k),r=coef(k+1);
  const a=ceilPositive(factor*abs(l-c),den[i]);
  const b=ceilPositive(root*factor*abs(2n*c-l-r),den[i]);
  if(a>A)A=a;if(b>B)B=b;
 }
 return [A,B];
}
function tailBound(primes,P){
 const limit=32*P;let total=ceilPositive(unit,BigInt(limit));
 for(const p of primes)if(p>P&&p<=limit)total+=ceilPositive(unit,BigInt(p)*BigInt(p));
 return total;
}
function directRegression(){
 for(const n of [4,8]){
  const primes=[2,3,5,7,11],row=binomialRow(n),pref=prefix(n,primes,11);
  const primorial=primes.reduce((v,p)=>v*BigInt(p),1n),D=primorial**BigInt(n+1);
  const numerator=Array(n+1).fill(0n);
  for(let mask=0;mask<2**primes.length;mask++){
   let supportWeight=1n,survival=primorial;
   for(let i=0;i<primes.length;i++){
    const p=BigInt(primes[i]);
    if((mask>>i)&1)survival=survival/p*(p-1n);
    else supportWeight*=p-1n;
   }
   for(let k=0;k<=n;k++)numerator[k]+=supportWeight*row[k]*survival**BigInt(k)*(primorial-survival)**BigInt(n-k);
  }
  for(let k=0;k<=n;k++){
   if(pref.current[k]*D>unit*numerator[k]||(pref.current[k]+pref.missing)*D<unit*numerator[k])throw Error('exact enumeration regression');
  }
 }
}
function run(oddPartProbe=false){
 directRegression();
 const P=50000,primes=primesUpTo(32*P),tail=tailBound(primes,P),records=[];
 const format=(lo,hi)=>[floorSigned(lo*outputUnit,unit).toString(),ceilSigned(hi*outputUnit,unit).toString()];
 for(const n of [16,36,64,100,144,196,256]){
  const k=3*n/4,root=BigInt(Math.sqrt(n)),factor=BigInt(n+1);
  if(root*root!==BigInt(n))throw Error('integer square root');
  const {current:B,missing:M}=prefix(n,primes,P),[dA,dB]=derivativeBounds(n,k,root);
  const a=factor*B[k],b=factor*root*(B[k+1]-B[k]);
  if(oddPartProbe){
   let odd=Number(root)/2;
   while(odd%2===0)odd/=2;
   const target=k+odd,[bound]=derivativeBounds(n,target,root);
   const value=factor*B[target];
   records.push({m:Number(root)/2,n,k:target,oddPart:odd,A:format(value-bound*tail,value+factor*M+bound*tail),derivativeBound:String(bound)});
   continue;
  }
  records.push({n,k,A:format(a-dA*tail,a+factor*M+dA*tail),B:format(b-factor*root*M-dB*tail,b+factor*root*M+dB*tail),derivativeBounds:[String(dA),String(dB)],missingPrefixNumerator:String(M)});
 }
 return {center:'3/4',prefixCutoff:P,tailSummedThrough:32*P,internalDenominator:String(unit),outputDenominator:String(outputUnit),tailLossUpperNumerator:String(tail),independentFiniteRegressionRows:[4,8],records,rootVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(process.argv.includes('--odd-part')),null,2));
