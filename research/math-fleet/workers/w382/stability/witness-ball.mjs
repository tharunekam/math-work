const witness=[0,1,2,4,5,7,8,9,14,15,16,18,29,33,34,36,37,38,42,44,45,47,49,62,63,65,66,67,71,73,74,76,77,78,82,84,85,87,88,89];
const W=new Set(witness);const external=Array.from({length:90},(_,i)=>i).filter(x=>!W.has(x));
const obstructions=new Map(external.map(x=>[x,[]]));
for(let d=1;3*d<90;d++) for(let a=0;a+3*d<90;a++){
  const ap=[a,a+d,a+2*d,a+3*d],out=ap.filter(x=>!W.has(x));
  if(!out.length)throw Error("witness contains an AP");
  if(out.length===1)obstructions.get(out[0]).push(ap.filter(i=>W.has(i)));
}
function closeBall(maximum) {
  const rows=[],inc=Array.from({length:40},()=>[]),live=new Int16Array(50);
  const allAP=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++) allAP.push([a,a+d,a+2*d,a+3*d]);
  const bySite=Array.from({length:90},(_,x)=>allAP.filter(ap=>ap.includes(x)));
  for(let x=0;x<50;x++)for(const triple of obstructions.get(external[x])){
    const idx=rows.length;rows.push(x);live[x]++;
    for(const j of triple)inc[witness.indexOf(j)].push(idx);
  }
  const hits=new Uint8Array(rows.length), selected=new Uint8Array(90);for(const x of witness)selected[x]=1;
  const deleted=[],counts=Array(maximum+1).fill(0),unsafe=counts.slice(),possible=counts.slice(),equals=counts.slice(),
    freeSteps=counts.slice(),examples=counts.map(()=>null),badCases=counts.map(()=>[]);
  function visit(start,room){
    const k=deleted.length;counts[k]++;
    if(room>=k){
      possible[k]++;
      const sites=external.filter((_,x)=>!live[x]);
      if(sites.length!==room)throw Error("availability");
      const picked=[];let mayExceed=false;
      function extensions(i){
        if(picked.length+sites.length-i<k)return;
        freeSteps[k]++;
        if(picked.length>=k){
          if(picked.length>k){mayExceed=true;return;}
          if(i===sites.length){equals[k]++;if(!examples[k])examples[k]={deleted:deleted.slice(),added:picked.slice()};return;}
        }
        if(i===sites.length)return;
        const x=sites[i];selected[x]=1;
        if(!bySite[x].some(ap=>ap.every(j=>selected[j]))){picked.push(x);extensions(i+1);picked.pop();}
        selected[x]=0;extensions(i+1);
      }
      extensions(0);
      if(mayExceed){unsafe[k]++;if(badCases[k].length<3)badCases[k].push({deleted:deleted.slice(),sites});}
    }
    if(k===maximum)return;
    for(let i=start;i<40;i++){
      let extra=0;
      for(const r of inc[i])if(hits[r]++===0&&--live[rows[r]]===0)extra++;
      deleted.push(witness[i]);selected[witness[i]]=0;
      visit(i+1,room+extra);
      selected[witness[i]]=1;deleted.pop();
      for(const r of inc[i])if(--hits[r]===0)live[rows[r]]++;
    }
  }
  visit(0,0);
  return {maximum,counts,candidatesForEquality:possible,over40:unsafe,exact40:equals,freeSearch:freeSteps,examples,badCases};
}
const maximum = Number(process.argv[2] ?? 6);
if (!Number.isInteger(maximum) || maximum < 0 || maximum > witness.length) throw Error("invalid deletion radius");
console.log(JSON.stringify(closeBall(maximum), null, 2));
