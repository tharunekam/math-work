function binomial(n,k){
 if(k<0||k>n)return 0n;k=Math.min(k,n-k);let p=1n;
 for(let i=1;i<=k;i++)p=p*BigInt(n-k+i)/BigInt(i);
 return p;
}
function intervalChoices(size,forcedIn,forcedOut,exterior){
 const universe=(1n<<BigInt(size))-1n;
 const pop=m=>{let n=0;for(;m;m&=m-1n)n++;return n};
 const bins=exterior.map(set=>[set,pop(set)]);let total=0n;
 for(let k=0;k<=size;k++){
  let lo=forcedIn,hi=universe&~forcedOut;
  for(const [set,card] of bins){if(card<=k)lo|=set;if(card>=k)hi&=set}
  if(!(lo&~hi))total+=binomial(pop(hi&~lo),k-pop(lo));
 }
 return total;
}
export {intervalChoices};
