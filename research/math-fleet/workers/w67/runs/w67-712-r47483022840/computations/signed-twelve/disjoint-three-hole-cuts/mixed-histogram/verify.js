
function verifyMixedHistogram() {
  const relations=[];
  for(let epsilon=0;epsilon<=1;epsilon++)for(let common=0;common<=8;common++)for(let ac=0;ac<=1;ac++)for(let bc=0;bc<=1;bc++){
    if(ac+bc!==1||common+epsilon+ac!==2||common+epsilon+1+bc!==4)continue;
    if(ac!==0||bc!==1||common!==2-epsilon)throw Error("row relation");
    relations.push({epsilon,common,ac,bc});
  }
  if(relations.length!==2)throw Error("row relation count");
  const high=[];
  for(let isolated=0;isolated<=1;isolated++)for(let member=0;member<=1;member++)for(let fromC=0;fromC<=1;fromC++)for(let incoming=0;incoming<=8;incoming++){
    if(10+4*member+2*fromC+4*incoming!==22+2*isolated)continue;
    if(fromC!==isolated||incoming!==3-member)throw Error("high-row congruence");
    high.push({isolated,member,fromC,incoming});
  }
  if(high.length!==4)throw Error("high-row count");
  for(let isolated=0;isolated<=1;isolated++)for(let incoming=0;incoming<=8;incoming++)
    if(6+4*incoming===22+2*isolated&&(isolated!==0||incoming!==4))throw Error("middle row status");
  const cases=[];
  for(let isolatedA=0;isolatedA<=1;isolatedA++)for(let isolatedE=0;isolatedE<=1;isolatedE++)for(let epsilon=0;epsilon<=1;epsilon++)
  for(let ca=0;ca<=1;ca++)for(let ce=0;ce<=1;ce++)for(let incomingA=0;incomingA<=8;incomingA++)for(let incomingE=0;incomingE<=8;incomingE++){
    if(4+2*ca+4*incomingA!==22+2*isolatedA)continue;
    if(4*epsilon+2*ce+4*incomingE!==22+2*isolatedE)continue;
    const highIsolates=3-isolatedA-isolatedE;
    if(ca+ce+highIsolates!==3)continue;
    if(isolatedA+isolatedE!==1)throw Error("isolated low-row count");
    const forced=isolatedA?6+epsilon:epsilon?7:8;
    const available=isolatedA?incomingA:incomingE;
    if(forced<=available)throw Error("incoming contradiction");
    cases.push({isolatedA,isolatedE,epsilon,ca,ce,incomingA,incomingE,forced,available,gap:forced-available});
  }
  if(cases.length!==4)throw Error("final case count");
  return {status:"PASS",relations,high,cases};
}

if(require.main===module)console.log(JSON.stringify(verifyMixedHistogram(),null,2));
module.exports={verifyMixedHistogram};
