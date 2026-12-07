export function macroInventories({idx,w,t,units},squareHexes,alternatives,n=52){
 const by=squareHexes.map(row=>row.map(h=>BigInt('0x'+h))),alts=alternatives.map(row=>row.map(h=>BigInt('0x'+h))),choices=[],all=(1n<<BigInt(n))-1n;
 for(let unit of units){const q=unit.k*t,squares=by[q]??[],domain=new Map();if(unit.ct===1){for(let s of squares)domain.set(s,['square',s.toString(16)]);}else{
  if(unit.pair){if(q===1)domain.set(1n,['raw',1]);else for(const a of alts[q-1]??[])for(const b of alts[q]??[])if(!(a&b))domain.set(a|b,['split-oblong',a.toString(16),b.toString(16)]);}
  for(let i=0;i<squares.length;i++)for(let j=i+1;j<squares.length;j++)if(!(squares[i]&squares[j]))domain.set(squares[i]|squares[j],['square-pair',squares[i].toString(16),squares[j].toString(16)]);
 }
 choices.push({k:unit.k,options:[...domain]});}
 choices.sort((a,b)=>a.options.length-b.options.length);const masks=new Map();let tests=0,nodes=0;const trail=[];
 function go(i,used){nodes++;if(i===choices.length){if(used&~all)throw Error('Oversized label');if(!masks.has(used))masks.set(used,trail.slice());return;}
 for(const [m,origin]of choices[i].options){tests++;if(used&m)continue;trail.push([choices[i].k,origin]);go(i+1,used|m);trail.pop();}}
 go(0,0n);return {idx,scale:t,side:w*t,domainSizes:choices.map(d=>[d.k,d.options.length]),tests,nodes,masks:[...masks].map(([m,a])=>[m.toString(16),a])};
}
