function checkCore(){
  let orientations=0,valid=0,squares=0,numerical=0;
  for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let word=0;word<2**(a*b);word++){
    orientations++;let A=Array(a).fill(0),B=Array(b).fill(0);
    for(let i=0;i<a;i++)for(let j=0;j<b;j++)if(word&(1<<(i*b+j)))B[j]++;else A[i]++;
    if(Math.max(...A,...B)>1)continue;valid++;
    if(a*b>a+b)throw Error("indegree bound");
    if(a>=2&&b>=2){if(a!==2||b!==2||![6,9].includes(word))throw Error("square");squares++;}
  }
  const D=22;
  for(let k=2;k<=11;k++)for(let heavy=0;heavy<=2;heavy++)for(let x=0;x<=D;x++)for(let y=0;y<=D;y++){
    if(heavy===0&&(x||y)||heavy===1&&(y||2*x<=D)||heavy===2&&(2*Math.min(x,y)<=D||11*Math.min(x,y)>6*D))continue;
    const deficiency=(k-heavy)*D/2+(heavy>=1?D-x:0)+(heavy===2?D-y:0);
    if(22*deficiency<11*k*D-12*D)throw Error("joint capacity");numerical++;
  }
  return {orientations,validIndegreePatterns:valid,alternatingSquares:squares,numerical};
}
console.log(JSON.stringify(checkCore(),null,2));
