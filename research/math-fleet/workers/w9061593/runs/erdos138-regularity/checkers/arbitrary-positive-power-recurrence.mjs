// Exact rational circle returns in every tested degree and exact recursion budgets.
let rational=0,nontrivial=0,maxFirst=0,budgets=0;const mod=(x,m)=>(x%m+m)%m;
for(const p of [5,7,11,13,17,23,31,37,43,61,79,97])for(let s=1;s<=12;s++)for(let Q=2;Q<=9;Q++)for(let a=1;a<p;a++){
 let found=0,err=0;for(let r=1;r<=p;r++){
 const y=Number(mod(BigInt(a)*BigInt(r)**BigInt(s),BigInt(p)));const dist=Math.min(y,p-y);
 if(Q*dist<=p){found=r;err=dist;break;}}
 if(!found)throw Error('rational recurrence');rational++;if(err>0)nontrivial++;maxFirst=Math.max(maxFirst,found);
}
for(let j=0;j<=8;j++)for(let Q=2n;Q<=12n;Q++){
 let A=4n*Q*Q,cost=0n,prod=1n,fact=1n;
 for(let i=0;i<j;i++){const D=8n*A*A;cost+=D;prod*=D;A=4n*A*A;fact*=BigInt(i+2);}
 const V=fact*Q**2n*prod,R=2n*cost+2n*V+A*V**BigInt(j)*Q+1n;
 if(R<2n*cost||R<V||R<A*V**BigInt(j)*Q)throw Error('overlap horizon');
 const logR=BigInt(R.toString(2).length),logUpper=(1n<<BigInt(6*(j+1)+6))*BigInt(Q.toString(2).length-1);
 if(logR>logUpper)throw Error('uniform power envelope');budgets++;
}
console.log(JSON.stringify({rational,nontrivial,maxFirst,budgets}));