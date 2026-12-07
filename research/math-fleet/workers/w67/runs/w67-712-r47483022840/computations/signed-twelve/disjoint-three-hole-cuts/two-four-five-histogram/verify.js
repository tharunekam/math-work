
function verifyMinimumIndegreeAndHistogramB() {
  const degreeChecks=[];
  for(let d=0;d<=5;d++)for(let incoming=0;incoming<=3;incoming++){
    const blanks=11-d-incoming;
    if(blanks<=2)throw Error("small indegree leaves too few blank pairs");
    degreeChecks.push({d,incoming,blanks});
  }
  const options={};
  for(const degree of [2,4,5])for(const isolated of [0,1]){
    const entries=[];
    for(let t=0;t<=2;t++)for(let q=0;q<=3;q++)for(let p=0;p<=7;p++){
      if(t+q+p<4)continue;
      if(degree===2&&t>1)continue;
      if(degree===4&&q>2)continue;
      if(degree===5&&p>6)continue;
      if(degree*(degree-1)/2+t+3*q+4*p===22+2*isolated)entries.push([t,q,p]);
    }
    options[degree+"/"+isolated]=entries;
  }
  if(options["5/0"].some(([t])=>t<1))throw Error("supported five-row without a low predecessor");
  const tSupportZero=options["2/0"].filter(([t])=>t===0);
  const pSupportOne=options["5/0"].filter(([t])=>t===1);
  const pIsolateZero=options["5/1"].filter(([t])=>t===0);
  if(JSON.stringify(tSupportZero)!=="[[0,3,3]]")throw Error("supported two-row type");
  if(JSON.stringify(pSupportOne)!=="[[1,1,2]]")throw Error("supported five-row type");
  if(JSON.stringify(pIsolateZero)!=="[[0,2,2]]")throw Error("isolated five-row type");
  const feasibleCounts=[];
  for(let supportedP=4;supportedP<=7;supportedP++){
    if(supportedP>4)continue;
    const isolatedP=7-supportedP;
    const requiredQ=2*tSupportZero[0][1]+supportedP*pSupportOne[0][1]+isolatedP*pIsolateZero[0][1];
    const availableQ=3*4;
    if(requiredQ<=availableQ)throw Error("missing Q arc contradiction");
    feasibleCounts.push({supportedP,isolatedP,requiredQ,availableQ,gap:requiredQ-availableQ});
  }
  return {status:"PASS",smallIndegreeCases:degreeChecks.length,minimumBlanks:Math.min(...degreeChecks.map(row=>row.blanks)),incomingOptions:options,finalCounts:feasibleCounts};
}

if(require.main===module)console.log(JSON.stringify(verifyMinimumIndegreeAndHistogramB(),null,2));
module.exports={verifyMinimumIndegreeAndHistogramB};
