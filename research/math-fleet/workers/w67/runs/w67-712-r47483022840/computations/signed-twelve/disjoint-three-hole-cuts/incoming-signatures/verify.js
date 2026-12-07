
function signatures() {
  const groups=[];
  const outgoingDegrees=[3,4,5],sizes=[2,4,6];
  for(let group=0;group<3;group++){
    const degree=outgoingDegrees[group],size=sizes[group],types=[];
    for(let iso=0;iso<=1;iso++)for(let t=0;t<=2;t++)for(let q=0;q<=4;q++)for(let p=0;p<=6;p++){
      if(t+q+p<4||t>2-(group===0?1:0)||q>4-(group===1?1:0)||p>6-(group===2?1:0))continue;
      if(degree*(degree-1)/2+2*t+3*q+4*p===22+2*iso)types.push({degree,iso,t,q,p});
    }
    const configs=[];
    function visit(start,rows){
      if(rows.length===size){configs.push(rows.slice());return;}
      for(let i=start;i<types.length;i++){rows.push(types[i]);visit(i,rows);rows.pop();}
    }
    visit(0,[]);groups.push(configs);
  }
  const sum=rows=>rows.reduce((s,r)=>[s[0]+r.iso,s[1]+r.t,s[2]+r.q,s[3]+r.p],[0,0,0,0]);
  const highByTotals=new Map();
  for(const rows of groups[2]){
    const key=sum(rows).join(",");
    if(!highByTotals.has(key))highByTotals.set(key,[]);
    highByTotals.get(key).push(rows);
  }
  const result=[];
  for(const ts of groups[0])for(const qs of groups[1]){
    if(sum(ts)[1]>1||sum(qs)[2]>6)continue;
    const used=sum(ts.concat(qs)),key=[3-used[0],6-used[1],16-used[2],30-used[3]].join(",");
    for(const ps of highByTotals.get(key)||[]){
      if(sum(ps)[3]<=15)result.push({ts,qs,ps});
    }
  }
  return result;
}

function assignHoleShapes(types,visit) {
  const supports=types.map((t,i)=>t.iso?-1:i).filter(i=>i>=0);
  const holes=[];
  function gen(vertices){
    if(!vertices.length){visit(holes);return;}
    const first=vertices[0];
    for(let i=1;i<vertices.length;i++)for(let j=i+1;j<vertices.length;j++){
      const mask=(1<<first)|(1<<vertices[i])|(1<<vertices[j]);
      holes.push(mask);gen(vertices.filter(v=>!(mask&(1<<v))));holes.pop();
    }
  }
  gen(supports);
}
function maximumCommon(types,i,j) {
  return Math.min(types[i].t,types[j].t)+Math.min(types[i].q,types[j].q)+Math.min(types[i].p,types[j].p);
}
function profileScreen(types,holes){
  const groups=[0,0,1,1,1,1,2,2,2,2,2,2];
  const names=["t","q","p"];
  const holePair=(i,j)=>holes.some(h=>(h&((1<<i)|(1<<j)))===((1<<i)|(1<<j)));
  let failures=0;
  for(let left=0;left<3;left++)for(let right=left;right<3;right++){
    let placeholders=0,needed=0;
    for(let a=0;a<12;a++)if(groups[a]===left)needed+=types[a][names[right]];
    if(left!==right)for(let a=0;a<12;a++)if(groups[a]===right)needed+=types[a][names[left]];
    for(let i=0;i<12;i++)if(groups[i]===left)for(let j=0;j<12;j++)if(groups[j]===right&&(left!==right||i<j)){
      const lower=holePair(i,j)?2:4;
      const common=maximumCommon(types,i,j);
      if(common<lower)placeholders++;
    }
    if(placeholders>needed)failures++;
  }
  return !failures;
}

function signatureDomains(types,holes){
  const groups=[0,0,1,1,1,1,2,2,2,2,2,2],groupMasks=[3,60,4032];
  const population=Array(4096).fill(0);for(let m=1;m<4096;m++)population[m]=1+population[m&(m-1)];
  const all=Array.from({length:4096},(_,i)=>i);
  const domains=types.map((v,i)=>all.filter(mask=>!(mask&(1<<i))&&population[mask&3]===v.t&&population[mask&60]===v.q&&population[mask&4032]===v.p));
  const pairLower=types.map((v,i)=>types.map((w,j)=>holes.some(h=>(h&(1<<i))&&(h&(1<<j)))?2:4));
  let rounds=0,removed=0;
  function allowed(i,a,j,b){
    const incomingA=Boolean(a&(1<<j)),incomingB=Boolean(b&(1<<i));
    if(incomingA&&incomingB)return false;
    const forks=population[a&b]+(incomingA?types[j].degree-1:incomingB?types[i].degree-1:0);
    const lower=pairLower[i][j];
    return forks>=lower&&forks<=lower+4;
  }
  while(true){
    rounds++;
    let changed=false;
    for(let i=0;i<12;i++){
      if(!domains[i].length)return {survives:false,rounds,removed};
      const keep=[];
      for(const a of domains[i]){
        let possible=true,minOut=0,maxOut=0,minDef=0,maxDef=0;
        for(let j=0;j<12&&possible;j++)if(i!==j){
          let outPossible=false,withoutPossible=false,lo=99,hi=-1;
          for(const b of domains[j]){
            if(!allowed(i,a,j,b))continue;
            const out=Boolean(b&(1<<i)),incoming=Boolean(a&(1<<j));
            const forks=population[a&b]+(incoming?types[j].degree-1:out?types[i].degree-1:0);
            lo=Math.min(lo,forks-pairLower[i][j]);hi=Math.max(hi,forks-pairLower[i][j]);
            if(out)outPossible=true;else withoutPossible=true;
          }
          if(!outPossible&&!withoutPossible)possible=false;
          if(!withoutPossible)minOut++;
          if(outPossible)maxOut++;
          minDef+=lo;maxDef+=hi;
        }
        if(possible&&minOut<=types[i].degree&&types[i].degree<=maxOut&&minDef<=4&&4<=maxDef)keep.push(a);
      }
      removed+=domains[i].length-keep.length;if(!keep.length)return {survives:false,rounds,removed,exhausted:i};
      if(keep.length!==domains[i].length){domains[i]=keep;changed=true;}
    }
    if(!changed)return {survives:true,rounds,removed,sizes:domains.map(d=>d.length)};
  }
}

function runCensus(){
  const combinations=signatures(),stats={signatureMultisets:combinations.length,markedShapes:0,classPairSurvivors:0,survivingSignatureMultisets:0,canonicalCases:0,finalSurvivors:0,roundHistogram:{}},cases=[];
  for(let index=0;index<combinations.length;index++){
    const config=combinations[index],types=config.ts.concat(config.qs,config.ps);
    const typeStrings=types.map(t=>[t.degree,t.iso,t.t,t.q,t.p].join(","));
    const names=[...new Set(typeStrings)],codes=typeStrings.map(s=>names.indexOf(s));
    const seen=new Set();let survivesScreen=false;
    assignHoleShapes(types,holes=>{
      stats.markedShapes++;
      if(!profileScreen(types,holes))return;
      stats.classPairSurvivors++;survivesScreen=true;
      const key=holes.map(mask=>codes.filter((_,i)=>mask&(1<<i)).sort((a,b)=>a-b).join(",")).sort().join("/");
      if(seen.has(key))return;seen.add(key);stats.canonicalCases++;
      const result=signatureDomains(types,holes);
      if(result.survives)stats.finalSurvivors++;
      stats.roundHistogram[result.rounds]=(stats.roundHistogram[result.rounds]||0)+1;
      cases.push({index,types,holes:holes.slice(),...result});
    });
    if(survivesScreen)stats.survivingSignatureMultisets++;
  }
  return {stats,cases};
}

if(require.main===module){
  const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
  const actual=runCensus();
  assert.deepEqual(actual,JSON.parse(fs.readFileSync(path.join(__dirname,"receipt.json"),"utf8")));
  console.log(JSON.stringify(actual.stats,null,2));
}
module.exports={runCensus,signatures,signatureDomains};
