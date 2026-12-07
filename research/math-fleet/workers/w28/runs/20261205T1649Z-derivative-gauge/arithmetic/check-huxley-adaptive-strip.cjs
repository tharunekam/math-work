"use strict";
function auditHuxley(){
  let boxes=0, classes=0, derivativeBounds=0, firstSites=0, pairs=0, edgeChanges=0, maxChanges=0, minimumTRatio1000=null;
  function assert(b,m){if(!b)throw Error(m)}
  const rows=[[10007,1,6000],[210037,7,24000],[330131,11,18000],[111007,3,54000],[700001,7,125000],[900011,9,168000]];
  for(const nums of rows){const [Q,b,U]=nums.map(BigInt);
    for(const [d0,e0] of [[1,1],[2,3],[3,2],[3,5],[1,11],[5,1]]) for(const [v0,v1] of [[1,4],[1,2],[2,3]]) {
      const d=BigInt(d0),e=BigInt(e0),S=BigInt(v0),vden=BigInt(v1),D=256n*d*e,M=U/D;
      if(M<4n)continue;assert(b*U<=2n*Q,"scope");
      const A=Q*(Q-b),trNum=1000n*A,trDen=16n*e*U*M*b*b;
      const tr=Number(trNum/trDen);assert(tr>=1000,"T smaller than M");minimumTRatio1000=minimumTRatio1000===null?tr:Math.min(tr,minimumTRatio1000);boxes++;
      const floor=(num,den)=>{const r=num%den;return num/den-(r<0n?1n:0n)};
      const first=Q/b+U+1n,last=Q/b+2n*U;
      let countFloor=0, countDirect=0;
      for(let k=0n;k<D;k+=d){
        classes++;const N=floor(Q-b*k,b*D);
        const betaNum=b*(D*N+k)-Q;assert(-b*D<betaNum&&betaNum<=0n,"horizontal origin");
        const start=floor(b*U-betaNum,b*D)+1n,end=floor(2n*b*U-betaNum,b*D);
        const changes=Number(start-(M+1n)+end-2n*M);assert(changes>=0&&changes<=5,"dyadic endpoints");
        edgeChanges+=changes;maxChanges=Math.max(changes,maxChanges);
        for(const y of [M,2n*M]){
          const disp=b*D*y+betaNum;let fact=1n;
          for(let j=1n;j<=5n;j++){
            fact*=j;
            const num=16n*U*fact*(M*D)**j*b**(j+1n),den=disp**(j+1n);
            assert(num>=den&&num<=100000n*den,"derivative comparison");
            derivativeBounds++;
          }
        }
        for(let m=start;m<=end;m++){
          const r=D*(m+N)+k, den=b*r-Q, numerator=Q*(r-1n);
          assert(r>=first&&r<=last&&r%d===0n,"residue class");
          countFloor+=Number((numerator*vden+2n*S*den)/(e*den*vden)-(numerator*vden+S*den)/(e*den*vden));
          firstSites++;
        }
      }
      for(let r=first;r<=last;r++)if(r%d===0n){
        const den=b*r-Q,num=Q*(r-1n),q0=num/den;
        for(let pp=q0+1n;pp<=q0+2n;pp++){
          const delta=(pp*den-num)*vden;
          if(pp%e===0n&&S*den<delta&&delta<=2n*S*den)countDirect++;
        }
      }
      assert(countFloor===countDirect,"strip cardinality");
      pairs+=countDirect;
    }
  }
  return {rational_centres:rows.length,boxes,residue_classes:classes,scaled_derivative_endpoint_inequalities:derivativeBounds,first_sites:firstSites,integer_pairs_checked:pairs,changed_endpoints_total:edgeChanges,largest_class_symmetric_difference:maxChanges,minimum_T_over_M_thousandths:minimumTRatio1000};
}
if(require.main===module) console.log(JSON.stringify(auditHuxley(),null,2));
module.exports={auditHuxley};
