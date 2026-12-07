'use strict';
function check(v,label){if(!v)throw Error(label);}
const cases=[];
for(const k of [6,7]){
  const logInitialT=13*k+22;
  const logBoostedT=13*k+37;
  const logClusteredT=13*k+41;
  const registeredExponentLog=3*2**(k+7);
  const maxLogWidthDenom=421+80*logClusteredT;
  const maxLogNegativeLogAgreement=81+16*logClusteredT;
  const maxLogRequiredLogPrime=501+96*logClusteredT;
  check(maxLogRequiredLogPrime<registeredExponentLog,'prime cutoff');
  check(maxLogNegativeLogAgreement<registeredExponentLog,'mass cutoff');
  check(maxLogWidthDenom<registeredExponentLog,'width comparison');
  cases.push({k,logInitialT,logBoostedT,logClusteredT,registeredExponentLog,maxLogWidthDenom,maxLogNegativeLogAgreement,maxLogRequiredLogPrime});
}
console.log(JSON.stringify({universalPowers:{firstRankPower:5,patchLogLossPower:6,firstAnchorLogLossPower:11,secondAnchorLogLossPower:16,finalUnionRankPower:80,requiredLogPrimePower:96},cases},null,2));
