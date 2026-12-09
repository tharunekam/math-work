"use strict";
const fs=require("node:fs");

function prepareCertificates(models) {
  const pairs = [];
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
  const edgeBits = Array.from({length:64},(_,m)=>pairs.reduce((z,[a,b],k)=>
    z|(((m>>a&1)&&(m>>b&1))<<k),0));
  const optionsAt = pairs.map((_,k)=>edgeBits.map((bits,m)=>({bits,m})).filter(x=>x.bits>>k&1));
  const loss = n=>n*(n-1)/2-1;
  const key = cols=>String.fromCharCode(...cols.slice().sort((a,b)=>a-b));
  const lookup = new Map();
  function permute(remaining,callback,prefix=[]) {
    if(!remaining.length){callback(prefix);return;}
    remaining.forEach((x,i)=>permute([...remaining.slice(0,i),...remaining.slice(i+1)],callback,[...prefix,x]));
  }
  for(let idx=0;idx<models.length;idx++){
    const rows=models[idx];
    for(let a=0;a<8;a++)for(let b=a+1;b<8;b++){
      const core=[0,1,2,3,4,5,6,7].filter(i=>i!==a&&i!==b);
      if(core.some((u,j)=>core.slice(0,j).some(v=>(rows[u]&rows[v])===0)))continue;
      permute(core,order=>{
        for(const extra of [[a,b],[b,a]]){
          const ord=[...order,...extra];
          const columns=Array.from({length:13},(_,p)=>ord.reduce((s,j,k)=>s|(((rows[j]>>p)&1)<<k),0));
          const tag=idx+256*ord.reduce((s,v,k)=>s+v*8**k,0);
          const label=key(columns),before=lookup.get(label);
          if(before!==undefined && before%256!==idx)throw Error("duplicate model");
          if(before===undefined || tag<before)lookup.set(label,tag);
        }
      });
    }
  }
  function choices(options,n,visit,start=0,used=0,picked=[]) {
    if(!n){visit(picked);return;}
    for(let j=start;j<=options.length-n;j++){
      const m=options[j];if(used&m)continue;
      picked.push(m);choices(options,n-1,visit,j+1,used|m,picked);picked.pop();
    }
  }
  function extensions(before,spent,bit,last,visit){
    const options=[...new Set(before)];
    for(let n=0;n<=5;n++){
      choices(options,n,selected=>{
        for(let fresh=0;fresh<=5-n;fresh++){
          const total=spent+loss(n+fresh);
          if(n+fresh<3 || before.length+fresh>13 || total+(last?0:2)>23 ||
            (last && before.length+fresh!==13))continue;
          const after=[...before];for(const m of selected)after[after.indexOf(m)] = m+bit;
          for(let i=0;i<fresh;i++)after.push(bit);
          visit(after,total);
        }
      });
    }
  }
  const groups=[];let count=0,baseCount=0;
  const reached=new Set();
  function privateSites(core){
    const index=groups.length,group={core,entries:[]};groups.push(group);
    const degrees=Array.from({length:6},(_,i)=>core.filter(m=>m>>i&1).length);
    function choose(i,columns,spent,privateCounts){
      if(i===6){
        if(spent+4>23||columns.length>13)return;
        const tags=[];baseCount++;
        extensions(columns,spent,64,false,(seven,cost7)=>{
          extensions(seven,cost7,128,true,eight=>{
            const canon=key(eight),tag=lookup.get(canon);
            if(tag===undefined||reached.has(canon))throw Error("incorrect coverage");
            reached.add(canon);count++;tags.push(tag);
          });
        });
        group.entries.push({privateCounts,tags});return;
      }
      for(let m=0;m<6-degrees[i];m++){
        if(degrees[i]+m<3)continue;
        choose(i+1,[...columns,...Array(m).fill(1<<i)],
          spent+loss(degrees[i]+m),[...privateCounts,m]);
      }
    }
    choose(0,core,0,[]);
  }
  function extend(left,core){
    if(!left){privateSites(core);return;}
    if(core.length===13)return;
    const first=31-Math.clz32(left&-left);
    for(const {bits,m} of optionsAt[first])if((bits&left)===bits)extend(left^bits,[...core,m]);
  }
  extend((1<<15)-1,[]);
  if(reached.size!==lookup.size||count!==142075||baseCount!==907||groups.length!==352)
    throw Error("incomplete certificate");
  return {groups,count,baseCount};
}

const models=fs.readFileSync(__dirname+"/rank-eight-masks.csv","utf8").trim().split(/\r?\n/).map(row=>row.split(",").map(Number));
const result=prepareCertificates(models);
process.stdout.write(JSON.stringify(result)+"\n");
