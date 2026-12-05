function verifySevenVertexCertificate(bytes) {
  const pop=n=>n.toString(2).split("1").length-1;
  const list=Array.from({length:128},(_,i)=>i), faces=list.filter(f=>pop(f)===3), tops=list.filter(f=>pop(f)===4);
  const columns=tops.map(t=>faces.map((f,i)=>(t&f)===f?i:-1).filter(i=>i>=0));
  const init=Int8Array.from(faces,f=>(f&15)===f?([14,13,11].includes(f)?1:-1):0);
  let offset=0;const counts=[0,0,0,0,0];
  function take(){if(offset>=bytes.length)throw Error("truncated certificate");return bytes[offset++];}
  function support(){let v=0n;for(let j=0;j<5;j++)v|=BigInt(take())<<BigInt(8*j);return v;}
  function rejectIf(condition,why){if(condition)throw Error(why+" at byte "+offset);}
  function verifyDependency(mask,state,exception){
    rejectIf(!mask||mask>>35n,"empty or oversized dependency");
    if(exception!==null)rejectIf(!(mask&(1n<<BigInt(exception))),"absent pivot in dependency");
    for(let i=0;i<35;i++)if(mask&(1n<<BigInt(i)))rejectIf(state[i]!==1&&i!==exception,"unsupported dependency");
    for(const col of columns){
      let hits=0;for(const i of col)if(mask&(1n<<BigInt(i)))hits++;
      rejectIf(hits%2!==0,"odd dependency coface");
    }
  }
  function check(state) {
    for(;;){
      const op=take();rejectIf(op>4,"unknown operation");counts[op]++;
      if(op===1){const i=take();rejectIf(i>=35||state[i]!==0,"invalid exclusion");verifyDependency(support(),state,i);state[i]=-1;continue;}
      if(op===4){verifyDependency(support(),state,null);return;}
      const j=take();rejectIf(j>=columns.length,"invalid physical coface");
      const col=columns[j], chosen=col.filter(i=>state[i]===1),open=col.filter(i=>state[i]===0);
      rejectIf(chosen.length!==1,"coface must have one marked member");
      if(op===0){rejectIf(open.length!==0,"unresolved leaf");return;}
      if(op===2){rejectIf(open.length!==1,"member is not forced");state[open[0]]=1;continue;}
      rejectIf(open.length<2,"invalid split");
      for(const i of open){const child=state.slice();child[i]=1;check(child);state[i]=-1;}
      return;
    }
  }
  check(init); rejectIf(offset!==bytes.length,"trailing data");
  return {bytes:offset,closedLeaves:counts[0]+counts[4],dependentExclusions:counts[1],
    forcedInclusions:counts[2],cofaceSplits:counts[3],dependentLeaves:counts[4]};
}

import { readFileSync } from "node:fs";
const path = new URL("./seven_vertex_stopping.b64", import.meta.url);
const bytes = Buffer.from(readFileSync(path, "utf8"), "base64");
console.log(JSON.stringify(verifySevenVertexCertificate(bytes)));
