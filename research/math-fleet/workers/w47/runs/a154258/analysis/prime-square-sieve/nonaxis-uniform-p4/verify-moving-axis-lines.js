function audit(){
 const F=[0n,1n];for(let i=2;i<=600;i++)F.push(F[i-1]+F[i-2]);
 const assert=(x,s)=>{if(!x)throw Error(s)};
 let ordinary=0,squared=0,spacing=0,cylinders=0,periods=0,ordinaryMax=0,squaredMax=0;
 for(let L=3;L<=90;L++){
  const A=F[2*L];assert(F[5*L]>A*A+A,"ordinary lower");assert(F[5*L-1]>A,"ordinary gap");
  const seen=[new Set(),new Set()];
  for(let b=5*L;b<=6*L;b++){
   const B=F[b];assert(B-A>A*A&&B>A*A,"spacing");assert(B*B-A*A>(B-1n)*(B-1n),"square interval");spacing+=3;
   for(let a=L;a<=2*L;a++){
    for(let k=0;k<2;k++){let d=k===0?B-F[a]:B*B-F[a]*F[a];assert(d>0n&&!seen[k].has(d),"injectivity");seen[k].add(d);if(k===0)ordinary++;else squared++}
   }
  }
  for(const P of [3,8,16,20,24,240,31920])for(let a=L;a<=2*L;a++){let n=0;for(let b=5*L;b<=6*L;b++)if((b-a)%P===0)n++;assert(n>=Math.floor((L+1)/P)&&n<=Math.ceil((L+1)/P),"cylinder");cylinders++}
 }
 for(let p=7;p<=1999;p++){let prime=true;for(let j=2;j*j<=p;j++)if(p%j===0){prime=false;break}if(!prime)continue;
 let a=0,b=1,n=0,oc=new Map(),sc=new Map();do{oc.set(a,(oc.get(a)||0)+1);let v=a*a%p;sc.set(v,(sc.get(v)||0)+1);[a,b]=[b,(a+b)%p];n++;assert(n<=p*p,"period") }while(a!==0||b!==1);
 let o=Math.max(...oc.values()),s=Math.max(...sc.values());assert(o<=8&&s<=16,"period bound");ordinaryMax=Math.max(o,ordinaryMax);squaredMax=Math.max(s,squaredMax);periods++;
 }
 return {ordinary,squared,spacing,cylinders,periods,ordinaryMax,squaredMax,scope:"Finite exact geometry, period fiber bounds and congruence counts; not a proof of the analytic sieve."}
}
console.log(JSON.stringify(audit(),null,2));
