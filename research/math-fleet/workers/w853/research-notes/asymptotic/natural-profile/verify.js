"use strict";
// Verify every term against the finite integer profile; floating point is unused.
function verify(profile){
 const {cells:M,units:unit,values}=profile,C=128,N=32768n;
 if(M!==4096||unit!==1000000||values.length!==M||values.some(v=>!Number.isSafeInteger(v)||v<=0))throw Error("profile format");
 const G=BigInt(unit),u=values.map(BigInt),min=u[0],max=u[M/2];
 for(let i=0;i<M;i++)if(u[i]!==u[M-1-i]||(i<M/2&&i>0&&u[i]<u[i-1]))throw Error("shape");
 if(min*100n<=108n*G||max*100n>=255n*G)throw Error("scale bounds");
 let total=0n,dist=0n,left=0n,err=0n;
 for(let j=0;j<M;j++){total+=u[j];dist+=BigInt(j)*u[j];}
 const den=4n*G*G*BigInt(M*M);
 for(let i=0;i<M;i++){
   const term=u[i]*(4n*dist+u[i]),diff=term>den?term-den:den-term;
   if(diff>err)err=diff;
   left+=u[i];dist+=2n*left-total;
 }
 if(err*100000n>=den)throw Error("midpoint residual");
 const cells=Array.from({length:C},(_,i)=>u[i*M/C]<u[(i+1)*M/C-1]?u[i*M/C]:u[(i+1)*M/C-1]);
 const bounds=cells.map((h,i)=>cells.map((_,j)=>h*BigInt(Math.max(0,Math.abs(i-j)-1))));
 let smallest=null,pair=null;
 for(let i=0;i<C;i++)for(let j=i;j<C;j++){
   let sum=0n;for(let k=0;k<C;k++)sum+=cells[k]*(bounds[i][k]<bounds[j][k]?bounds[i][k]:bounds[j][k]);
   if(smallest===null||sum<smallest){smallest=sum;pair=[i,j];}
 }
 const oden=G*G*BigInt(C*C)*N,onum=smallest*(N-BigInt(C));
 if(onum*100n<=39n*oden)throw Error("coarse overlap");
 return {cells:M,units:unit,min:String(min),max:String(max),maxMidpointResidualNumerator:String(err),midpointDenominator:String(den),coarsePartition:C,minimizingPair:pair,overlapNumeratorAt32768:String(onum),overlapDenominatorAt32768:String(oden)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
