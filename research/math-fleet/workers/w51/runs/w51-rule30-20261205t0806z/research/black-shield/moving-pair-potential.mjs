import {readFileSync} from "node:fs";

async function checkMovingPotential(source) {
  const encoded = BigInt(source.match(/private def table : Nat := (\d+)/)[1]);
  const delay = Array.from({length:128},(_,word)=>Number((encoded >> BigInt(4*word)) & 15n));
  const width=18, size=2**width, mask=size-1;
  function tick(word) { return (((word<<1)|1)^(word|(word>>>1)))>>>0; }
  function advance(word,ticks) {
    for (let time=0;time<ticks;time++) word=tick(word);
    return (word>>>2)&mask;
  }
  for (let word=0;word<2048;word++) {
    let row=word,first=0;
    while ((row&3)!==2 && first<9) { row=tick(row); first++; }
    if ((row&3)!==2 || first!==delay[word%128]) throw Error("First-pair delay disagreed");
  }
  const states=[], labels=[], index=new Int32Array(size);
  index.fill(-1);
  for (let word=0;word<size;word++) {
    const ticks=delay[word%128];
    if (ticks>=8 && delay[advance(word,ticks)%128]>=8) {
      index[word]=states.length; states.push(word); labels.push(ticks);
    }
  }
  const edges=[];
  let graphTransitions=0;
  for (let vertex=0;vertex<states.length;vertex++) {
    const successors=new Set(),ticks=labels[vertex],limit=2**(ticks+2);
    for (let tail=0;tail<limit;tail++) {
      const next=index[advance(states[vertex]+size*tail,ticks)];
      graphTransitions++;
      if (next>=0) successors.add(next);
    }
    edges.push([...successors]);
    if (vertex%256===255) await new Promise(resolve=>setTimeout(resolve,0));
  }
  const heights=states.map((word,vertex)=>Math.max(0,3*labels[vertex]-26+
    Math.max(0,3*delay[advance(word,labels[vertex])%128]-26)));
  let changed=true,passes=0;
  while (changed && passes<states.length) {
    changed=false;
    for (let vertex=0;vertex<states.length;vertex++) {
      for (const next of edges[vertex]) {
        const value=3*labels[vertex]-26+heights[next];
        if (value>heights[vertex]) { heights[vertex]=value; changed=true; }
      }
    }
    passes++;
  }
  if (changed) throw Error("Positive weighted cycle");
  const potential=new Uint8Array(size);
  for (let word=0;word<size;word++) if (delay[word%128]===9) potential[word]=1;
  for (let vertex=0;vertex<states.length;vertex++) potential[states[vertex]]=heights[vertex];
  const histogram={};
  for (const value of potential) {
    if (value>4) throw Error("Potential bound failed");
    histogram[value]=(histogram[value]??0)+1;
  }
  // Reduced decision diagram. References 0..4 denote the five constant leaves.
  const nodes=[],unique=new Map();
  let layer=Array.from(potential);
  for (let variable=17;variable>=0;variable--) {
    const next=[],half=layer.length/2;
    for (let position=0;position<half;position++) {
      const lo=layer[position],hi=layer[position+half];
      let reference=lo;
      if (lo!==hi) {
        const key=variable+","+lo+","+hi;
        reference=unique.get(key);
        if (reference===undefined) {
          reference=nodes.length+5; nodes.push({variable,lo,hi}); unique.set(key,reference);
        }
      }
      next.push(reference);
    }
    layer=next;
  }
  const root=layer[0];
  function read(word) {
    let reference=root;
    while (reference>=5) {
      const node=nodes[reference-5];
      reference=((word>>>node.variable)&1) ? node.hi : node.lo;
    }
    return reference;
  }
  for (let word=0;word<size;word++) {
    if (read(word)!==potential[word]) throw Error("Decision diagram disagreed");
  }
  function integerAdvance(word,ticks) {
    for (let time=0;time<ticks;time++) word=(2n*word+1n)^(word|(word/2n));
    return Number((word/4n)%262144n);
  }
  let highWords=0,comparisons=0;
  for (let word=0;word<size;word++) {
    const ticks=delay[word%128];
    if (ticks<8) continue;
    highWords++;
    for (let tail=0;tail<2**(ticks+2);tail++) {
      const next=integerAdvance(BigInt(word)+262144n*BigInt(tail),ticks);
      if (3*ticks+read(next)>26+read(word)) throw Error("Weighted inequality failed");
      comparisons++;
    }
    if (highWords%32===0) await new Promise(resolve=>setTimeout(resolve,0));
  }
  const cycle=[
    {state:12716,delay:8,tail:18,next:213811},
    {state:213811,delay:9,tail:9,next:125996},
    {state:125996,delay:8,tail:128,next:72179},
    {state:72179,delay:9,tail:36,next:15283},
    {state:15283,delay:9,tail:9,next:7763},
    {state:7763,delay:9,tail:9,next:12716}
  ];
  for (const edge of cycle) {
    if (delay[edge.state%128]!==edge.delay ||
        integerAdvance(BigInt(edge.state)+262144n*BigInt(edge.tail),edge.delay)!==edge.next ||
        3*edge.delay+read(edge.next)!==26+read(edge.state)) throw Error("Sharp cycle failed");
  }
  return {width,graph_vertices:states.length,graph_edges:edges.reduce((n,e)=>n+e.length,0),
    graph_transition_comparisons:graphTransitions,relaxation_passes:passes,
    high_words:highWords,high_completion_comparisons:comparisons,
    potential_bound:4,potential_histogram:histogram,decision_diagram:{nodes,root},
    decision_diagram_compared_words:size,lower_delays:[0,7],lower_delay_slack:26-21-4,
    weighted_inequality:"3*delay(x)+potential(next) <= 26+potential(x)",
    pair_time_bound:"floor((26*n+4)/3)",abstract_sharp_cycle:cycle,all_passed:true,
    kernel_verified:false,physical_translation_verified:false,root_proved:false};
}
function verifyPotentialSource(source, diagram) {
  const match=source.match(/private def nodes : Nat := (\d+)/);
  if (!match) throw Error("Missing potential node table");
  const encoded=BigInt(match[1]),decoded=[];
  for (let index=0;index<diagram.nodes.length;index++) {
    const record=(encoded >> BigInt(25*index)) & 33554431n;
    const node={variable:Number(record%32n),lo:Number((record/32n)%1024n),hi:Number((record/32768n)%1024n)};
    if (JSON.stringify(node)!==JSON.stringify(diagram.nodes[index])) throw Error("Packed node mismatch");
    if (node.variable>=18 || node.lo>=index+5 || node.hi>=index+5) throw Error("Invalid node order");
    decoded.push(node);
  }
  if ((encoded >> BigInt(25*diagram.nodes.length))!==0n) throw Error("Trailing packed data");
  const root=Number(source.match(/def potential \(word : Nat\) : Nat := read word 19 (\d+)/)[1]);
  if (root!==diagram.root) throw Error("Root reference mismatch");
  const histogram={};
  for (let word=0;word<262144;word++) {
    let reference=root,result=0;
    for (let fuel=19;fuel>0;fuel--) {
      if (reference<5) { result=reference; break; }
      const node=decoded[reference-5];
      reference=(word & (2**node.variable)) ? node.hi : node.lo;
    }
    histogram[result]=(histogram[result]??0)+1;
  }
  return {nodes:decoded.length,root,packed_node_fields:3*decoded.length,
    compared_initial_words:262144,potential_histogram:histogram,all_passed:true,
    kernel_verified:false,root_proved:false};
}
const source=readFileSync(process.argv[2],"utf8");
const checked=await checkMovingPotential(source);
checked.packed_source=verifyPotentialSource(readFileSync(process.argv[3],"utf8"),checked.decision_diagram);
console.log(JSON.stringify(checked,null,2));
