"use strict";
function forcedRows(reader,exceptions) {
  const recorded = new Map(exceptions.map(row=>[row.index,row.z]));
  const selected = [];
  const census = {positive:0,literal:0,rank:0};
  reader.observe = (st,parent,args)=>{
    const i=reader.index-1;
    if(recorded.has(i) && String(args.z)!==recorded.get(i))throw Error("Changed original cutoff "+i);
    const why=st.c?"positive":args.literal?"literal":recorded.has(i)?"rank":null;
    if(why){selected.push([i,args.tag]);census[why]++;}
  };
  const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];let nodes=0;
  while(stack.length){const [st,parent]=stack.pop(),old=reader.step(st,parent);nodes++;
    for(let j=old.children.length-1;j>=0;j--)stack.push([old.children[j],old.z]);}
  if(nodes!==369516||reader.index!==278368||selected.length!==new Set(selected.map(r=>r[0])).size)throw Error("Incomplete reconstruction");
  return {nodes,priced:reader.index,position:reader.position(),census,selected};
}
module.exports={forcedRows};
