function minimizeCertificate(packet) {
  const rs=packet.database, bound=packet.bound;
  const bits=m=>{const xs=[];while(m){const b=m&-m;xs.push(31-Math.clz32(b));m^=b}return xs};
  const pop=m=>{let c=0;while(m){c++;m&=m-1}return c};
  function graph(n,edges) {
    const out=Array(n).fill(0);
    for(const [i,j] of edges){out[i]|=1<<j;out[j]|=1<<i}
    return out;
  }
  function extend(row,b) {
    const [n,edges,pivot]=row,fresh=3-pop(b),aa=graph(n+fresh,edges);
    for(let x of [...bits(b),...Array.from({length:fresh},(_,i)=>n+i)]) {
      aa[pivot]|=1<<x;aa[x]|=1<<pivot;
    }
    return aa;
  }
  const graphs=rs.map(r=>graph(r[0],r[1]));
  const heights=rs.map(()=>0);
  for(let i=0;i<rs.length;i++){
    for(const [,a] of rs[i][4])if(a%2===0)heights[i]=Math.max(heights[i],1+heights[a/2]);
  }
  function embed(small,big) {
    const ns=small.length,nb=big.length;
    if(ns>nb)return null;
    const sNeighbors=small.map(bits),sDegrees=small.map(pop),bDegrees=big.map(pop);
    const sSeq=sDegrees.slice().sort((x,y)=>y-x),bSeq=bDegrees.slice().sort((x,y)=>y-x);
    if(sSeq.some((d,i)=>d>bSeq[i]))return null;
    let cand=sDegrees.map(d=>bDegrees.reduce((m,b,i)=>b>=d?m|(1<<i):m,0));
    for(let round=0;round<4;round++){
      const next=cand.map((mask,v)=>bits(mask).reduce((m,x)=>sNeighbors[v].every(w=>(big[x]&cand[w])!==0)?m|(1<<x):m,0));
      if(next.some(m=>!m))return null;
      if(next.every((m,i)=>m===cand[i]))break;cand=next;
    }
    const map=Array(ns).fill(-1);let budget=2500;
    function go(used) {
      if(--budget<0)return false;
      let pivot=-1,opts=0,best=Infinity;
      for(let v=0;v<ns;v++)if(map[v]<0){
        let m=cand[v]&~used;
        for(const w of sNeighbors[v])if(map[w]>=0)m&=big[map[w]];
        if(!m)return false;
        const priority=256*pop(m)-sDegrees[v];
        if(priority<best){best=priority;pivot=v;opts=m}
      }
      if(pivot<0)return true;
      for(let x of bits(opts)){map[pivot]=x;if(go(used|(1<<x)))return true}
      map[pivot]=-1;return false;
    }
    return go(0)?map:null;
  }
  const encode=map=>map.every((v,i)=>v===i)?0:map.reduce((c,v,i)=>c+(BigInt(v)<<(5n*BigInt(i))),0n).toString();
  const options=rs.map(r=>r[4].map(()=>[]));
  for(let i=0;i<rs.length;i++)for(let a=0;a<rs[i][4].length;a++){
    const [b,act,perm]=rs[i][4][a];if(act%2===1)continue;
    const target=act/2,big=extend(rs[i],b);
    options[i][a].push([target,perm]);
    for(let j=0;j<rs.length;j++){
      if(j===target||heights[j]>=heights[i]||rs[j][0]>big.length)continue;
      const map=embed(graphs[j],big);if(map)options[i][a].push([j,encode(map)]);
    }
  }
  const cost=Array(rs.length).fill(1),attract=Array(rs.length).fill(0);
  const preorder=Array.from(rs.keys()).sort((a,b)=>heights[a]-heights[b]);
  for(const i of preorder) {
    for(const op of options[i]) if(op.length) {
      for(const [j] of op)attract[j]++;
      cost[i]+=Math.min(...op.map(([j])=>cost[j]));
    }
  }
  const rankOptions=op=>op.slice().sort((a,b)=>(cost[a[0]]/(1+attract[a[0]]))-(cost[b[0]]/(1+attract[b[0]])));
  const selected=new Map();
  function visit(i){
    if(selected.has(i))return;
    const moves=rs[i][4].map(([b,act,perm],a)=>{
      if(act%2===1)return [b,act,perm];
      const alternatives=rankOptions(options[i][a]);
      const [j,p]=alternatives.find(x=>selected.has(x[0]))||alternatives[0];
      visit(j);return [b,2*j,p]
    });
    selected.set(i,moves);
  }
  visit(packet.root_index);
  const order=[...selected.keys()],ids=new Map(order.map((r,i)=>[r,i]));
  const out=order.map(i=>[...rs[i].slice(0,4),selected.get(i).map(([b,act,p])=>
    act%2?[b,act,p]:[b,2*ids.get(act/2),p])]);
  return {...packet,root_index:out.length-1,database:out};
}

function rowDeclarations(packet) {
  const pair = p => '('+p[0]+','+p[1]+')';
  const move = m => '('+m[0]+','+m[1]+','+m[2]+')';
  const list = xs => '['+xs.join(',')+']';
  const declarations=packet.database.map(([count,edges,pivot,denials,moves],i) =>
    'private def certRow'+i+' : QuotientRow :=\n  ⟨'+count+', '+
    list(edges.map(pair))+', '+pivot+', '+list(denials)+', '+list(moves.map(move))+'⟩');
  declarations.push('private def certificateRows : Array QuotientRow := #['+
    packet.database.map((_,i)=>'certRow'+i).join(',')+']');
  declarations.push('private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default');
  return declarations.join('\n\n')+'\n';
}

function checkDeclarations(size) {
  const checks=Array.from({length:size},(_,i)=>
    'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'+
    'private theorem certChecked'+i+' : quotientOK certificateDB '+i+' = true := by decide +kernel');
  checks.push('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'+
    'private theorem certAllChecked (i : Fin '+size+') : quotientOK certificateDB i = true := by\n'+
    '  fin_cases i\n'+Array.from({length:size},(_,i)=>'  · exact certChecked'+i).join('\n'));
  return checks.join('\n\n')+'\n';
}

const fs = require('node:fs');
const p=minimizeCertificate(JSON.parse(fs.readFileSync(process.argv[2], 'utf8')));
for (const row of p.database) {
  if (row[4].length) continue;
  const [n,edges,v,denials]=row;
  const degree=edges.filter(e=>e.includes(v)).length;
  const required=(n-1-degree)+(p.bound-n)-(3-degree)+1;
  row[3]=denials.sort((a,b)=>a-b).slice(0,required);
}
fs.mkdirSync(process.argv[3], {recursive:true});
fs.writeFileSync(process.argv[3]+'/triangle16.json',JSON.stringify(p)+'\n');
fs.writeFileSync(process.argv[3]+'/Rows.lean.inc',rowDeclarations(p));
fs.writeFileSync(process.argv[3]+'/Checks.lean.inc',checkDeclarations(p.database.length));
