function checkMaximum(){
 const D=176;let priced=0,thirdOnSmaller=0,thirdOnLarger=0,withoutThird=0;
 for(let x=0;x<=D;x++)for(let y=x;y<=D;y++){if(16*(x+y)<=27*D)continue;
  if(8*x<=3*(x+y))withoutThird++;
  for(let c=0;c<=D;c++){if(8*x>3*(x+y+c))continue;
   if(y+c<=D)thirdOnLarger++;
   if(x+c>D)continue;thirdOnSmaller++;
   if(22*y<=21*D || 6*(D-x-c)>=D || 22*(D-y)>=D)throw Error("two-label root");
  }priced++;
 }
 if(thirdOnLarger||withoutThird)throw Error("unexpected third role");
 let tournaments=0;
 for(let n=2;n<=6;n++){let edge=n*(n-1)/2;for(let word=0;word<2**edge;word++){
   let a=Array.from({length:n},(_,i)=>1+((word>>>((3*i)%11))+i)%9),load=Array(n).fill(0),q=0,lo=0,e=0;
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){q+=a[i]*a[j];lo+=Math.min(a[i],a[j]);if(word&(1<<e++))load[i]+=a[j];else load[j]+=a[i];}
   if(load.reduce((s,v,i)=>s+v*a[i],0)!==q||load.reduce((s,v)=>s+v,0)<lo)throw Error("tournament load");tournaments++;
 }}
 return {grid:D,largeOrderedPairs:priced,thirdOnSmaller,thirdOnLarger,withoutThird,tournaments};
}
console.log(JSON.stringify(checkMaximum(),null,2));
