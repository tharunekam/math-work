function pivots(packet,variables){
 const clauses=packet.physical.concat(packet.rows.map(r=>r.clause));
 const masks=clauses.map(c=>{let p=0n,q=0n;for(const l of c){const v=1n<<BigInt(Math.abs(l));if(l>0)p|=v;else q|=v}return [p,q]});
 const proof=[],stats={rows:packet.rows.length,hints:0,positive:0,negative:0,conflicts:0,scan_literals:0,bitset_tests:0};
 for(const [offset,line] of packet.rows.entries()){
  const id=packet.base+offset,as=new Int8Array(variables+1),steps=[];
  for(const l of line.clause){if(as[Math.abs(l)])throw Error("repeated premise");as[Math.abs(l)]=-Math.sign(l)}
  let ended=false;
  for(const j of line.hints){if(j>=id||ended)throw Error("bad row order");let x=0,hits=0;
   for(const l of clauses[j]){stats.scan_literals++;const t=as[Math.abs(l)]*Math.sign(l);if(t>0)throw Error("satisfied clause");if(t===0){x=l;hits++}}
   if(hits>1)throw Error("not unit");
   if(!hits){steps.push([j,0]);ended=true;stats.conflicts++}
   else{steps.push([j,x]);as[Math.abs(x)]=Math.sign(x);if(x>0)stats.positive++;else stats.negative++}stats.hints++
  }
  if(!ended)throw Error("missing conflict");
  // Independent replay by bitwise difference, without reading any literal list.
  let [neg,pos]=masks[id];for(const [j,x] of steps){const [a,b]=masks[j];const left=a&~neg,right=b&~pos;stats.bitset_tests+=2;
   if(x===0){if(left||right)throw Error("false empty")}else{const bit=1n<<BigInt(Math.abs(x));
     if(x>0){if(left!==bit||right!==0n)throw Error("false positive");pos|=bit}
     else{if(right!==bit||left!==0n)throw Error("false negative");neg|=bit}}
  }
  proof.push(steps)
 }
 if(masks.at(-1)[0]||masks.at(-1)[1])throw Error("nonempty conclusion");return {proof,stats}
}
export { pivots };
