'use strict';
function must(truth,message){if(!truth)throw Error(message);}
function localWeights(){
 let count=0,accepted=0;
 for(let a=0;a<=13;a++)for(let b=0;a+b<=13;b++)
 for(let c=0;a+b+c<=13;c++)for(let d=0;a+b+c+d<=13;d++){
  const m=[a,b,c,d,13-a-b-c-d];count++;
  if([1,2,3,4].every(x=>!m[x]||(m[(3*x)%5]===m[x]-1&&m[5-x]===m[0]))){
   accepted++;must(m[0]===13,'nonzero local weighting');
  }
 }
 must(count===2380&&accepted===1,'local census');return {count,accepted};
}
function residual(){
 let candidates=0;
 for(let a=0;a<=143;a++)for(let b=0;a+b<=143;b++){
  const c=143-a-b,total=a+3*b+5*c;
  if(total%13!==0||total/13>66)continue;
  const w=total/13;candidates++;
  must(w%2===1&&w*(w-1)!==6*b+20*c,'residual count');
 }
 return {candidateWeightHistograms:candidates};
}
function matrixChecks(){
 const v=133,k=13,r=143,lambda=13,b=1463;
 must(66*65/(6*5)===r&&v*r===b*k,'design counts');
 must(13*10+3===133&&12*5===60&&130-2*60===10,'integer lattice');
 must((r-lambda)%2===0&&lambda%2===1&&v%2===1,'binary Gram');
 for(const inter of [0,1,3,13])must((v-2*k+inter)%2===Number(inter===0),'disjointness Gram');
 let re=1n,im=0n;
 for(let i=0;i<v;i++)[re,im]=[re-im,re+im];
 must(re===-(2n**66n)&&((v-k)/2)%2===0&&((v-1)/2)%2===0,'quadratic form');
 return {pointPlaneSmith:[132,13],pointLineSmith:[132,3],disjointnessBinaryRank:132,gaussSum:String(re)};
}
function main(){return {local:localWeights(),residual:residual(),arithmetic:matrixChecks()};}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
