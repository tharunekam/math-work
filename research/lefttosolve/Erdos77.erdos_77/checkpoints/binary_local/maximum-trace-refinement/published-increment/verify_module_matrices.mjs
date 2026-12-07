function checkSaturatedMatrices() {
  const cases=[];
  for(let redCap=2;redCap<=4;redCap++) for(let blueCap=2;blueCap<=4;blueCap++){
    const a=blueCap,b=redCap,edges=a*b,limit=2**edges;
    const records=[];
    for(let s=0;s<1<<(a+b+1);s++){
      const anchor=(s>>(a+b))&1;
      let na=0,nb=0,crossing=0;
      for(let i=0;i<a;i++) if(s&(1<<i)){na++;for(let j=0;j<b;j++) if(s&(1<<(a+j)))crossing|=1<<(i*b+j);}
      for(let j=0;j<b;j++) if(s&(1<<(a+j))) nb++;
      const redPossible=na<=1 && (!anchor||nb===0), bluePossible=nb<=1 && (!anchor||na===0);
      if(redPossible||bluePossible)records.push([crossing,redPossible&&na+nb+anchor*(redCap-1)>redCap,bluePossible&&na+nb+anchor*(blueCap-1)>blueCap]);
    }
    const relevant=records.filter(x=>x[1]||x[2]);
    let accepted=0,disagree=0;
    for(let m=0;m<limit;m++){
      const actual=!relevant.some(([cross,redExceed,blueExceed])=>(redExceed&&(cross&m)===cross)||(blueExceed&&(cross&m)===0));
      let good=true;
      for(let i=0;i<a;i++){let hasBlue=false;for(let j=0;j<b;j++)if(!(m&(1<<(i*b+j))))hasBlue=true;if(!hasBlue)good=false;}
      for(let j=0;j<b;j++){let hasRed=false;for(let i=0;i<a;i++)if(m&(1<<(i*b+j)))hasRed=true;if(!hasRed)good=false;}
      if(actual!==good)disagree++;
      if(actual)accepted++;
    }
    const predicted=(2**b-1)**a+(2**a-1)**b-limit;
    if(accepted!==predicted||disagree)throw Error("matrix classification failure");
    cases.push({redCap,blueCap,labelledMatrices:limit,vertexSubsetsPerMatrix:2**(a+b+1),
      relevantMonochromaticObstructions:relevant.length,admissibleMatrices:accepted,
      closedForm:predicted,classificationMismatches:disagree});
  }
  return cases;
}

process.stdout.write(JSON.stringify(checkSaturatedMatrices(), null, 2)+"\n");
