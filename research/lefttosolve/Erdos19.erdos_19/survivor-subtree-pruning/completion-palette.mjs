const POP=Array.from({length:4096},(_,x)=>{let n=0;for(;x;x&=x-1)n++;return n;});
const COST=[0,0,0,2,5,9];
const ALL_MASKS=Array.from({length:4096},(_,m)=>m).filter(m=>POP[m]>=3&&POP[m]<=5).sort((a,b)=>POP[a]-POP[b]||a-b);
function availableFuture(p) {
  const loss=p.reduce((a,m)=>a+COST[POP[m]],0);
  const minimum=Math.max(3,...p.map(m=>POP[m]));
  const rem=23-loss;
  const candidates=ALL_MASKS.filter(m=>POP[m]>=minimum&&COST[POP[m]]<=rem&&p.every(r=>POP[r&m]<=1));
  return {rem,candidates,limit:Math.min(11-p.length,Math.floor(rem/COST[minimum]))};
}
function allOldColors(rows, f) {
  const order=rows.map((m,i)=>[i,rows.filter(q=>q!==m&&(m&q)).length]).sort((a,b)=>b[1]-a[1]||a[0]-b[0]).map(x=>x[0]);
  const assigned=Array(rows.length).fill(-1);
  const search=(n,used,target)=>{
    if(n===order.length)return used===target&&f(assigned,used);
    if(used+order.length-n<target)return false;
    const i=order[n];let forbidden=0;
    for(let j=0;j<rows.length;j++)if(assigned[j]>=0&&(rows[i]&rows[j]))forbidden|=1<<assigned[j];
    for(let c=0;c<Math.min(used+1,target);c++)if(!(forbidden&(1<<c))){
      assigned[i]=c;let good=search(n+1,Math.max(used,c+1),target);assigned[i]=-1;if(good)return true;
    }
    return false;
  };
  for(let k=1;k<=5;k++)if(search(0,0,k))return true;
  return false;
}
function hallProof(p, spec) {
  const {rem,candidates,limit}=spec;
  let checked=0, colorable=false, result, containsLinear=true;
  const challenge=(edges,need,budget)=>{
    if(!need)return true;
    if(edges.length<need)return false;
    let floor=0;for(let i=0;i<need;i++)floor+=COST[POP[edges[i]]];
    if(floor>budget)return false;
    if(need===1)return true;
    for(let i=0;i<=edges.length-need;i++){
      const m=edges[i],cost=COST[POP[m]];
      if(cost*need>budget)break;
      const next=[];
      for(let j=i+1;j<edges.length;j++)if(POP[m&edges[j]]<=1)next.push(edges[j]);
      if(challenge(next,need-1,budget-cost))return true;
    }
    return false;
  };
  allOldColors(p,(colors,k)=>{
    colorable=true;checked++;
    if(k+limit<=5||candidates.length===0){
      result={kind:'capacity',colors:[...colors],k};return true;
    }
    const occupied=Array(5).fill(0);p.forEach((m,i)=>{occupied[colors[i]]|=m;});
    const availability=candidates.map(m=>occupied.reduce((a,members,c)=>a|((m&members)?0:1<<c),0));
    const tests=[];let neededCompatibility=false;
    for(let S=0;S<31;S++){
      const size=POP[S];if(size>=limit)continue;
      const required=size+1,eligible=candidates.filter((m,j)=>(availability[j]&~S)===0);
      if(eligible.length<required) continue;
      const summed=eligible.slice(0,required).reduce((n,m)=>n+COST[POP[m]],0);
      if(summed>rem)continue;
      neededCompatibility=true;
      if(challenge(eligible,required,rem))return false;
      tests.push([S,eligible.length]);
    }
    result={kind:neededCompatibility?'linear-hall':'hall',colors:[...colors],k,tests};
    return true;
  });
  return {colorable,checked,result};
}
function sweep(models) {
  const stats={models:models.length,cap:0,hall:0,linearHall:0,failed:0,alreadyHard:0,
               nonterminalCap:0,nonterminalHall:0,physicalChildrenEliminatedFromTheseParents:0,
               physicalChildrenOfCertifiedHallParents:0,oldColoringsTested:0,examples:[]}, tape=[];
  for(let i=0;i<models.length;i++){
    const p=models[i],s=availableFuture(p),a=hallProof(p,s);
    stats.oldColoringsTested+=a.checked;
    const r=a.result;
    if(!r){if(a.colorable)stats.failed++;else stats.alreadyHard++;tape.push(null);continue}
    if(r.kind==='capacity')stats.cap++;else if(r.kind==='hall')stats.hall++;else stats.linearHall++;
    if(s.candidates.length){
      if(r.kind==='capacity')stats.nonterminalCap++;
      else {stats.nonterminalHall++;stats.physicalChildrenOfCertifiedHallParents+=s.candidates.length;}
      stats.physicalChildrenEliminatedFromTheseParents+=s.candidates.length;
    }
    if(r.kind!=='capacity'&&stats.examples.length<5)stats.examples.push({i,rows:p,limit:s.limit,candidates:s.candidates.length,...r});
    tape.push(r.colors);
  }
  return {stats,tape};
}
function coverAtMostTwo(p,s,fullOnly=false) {
   if(s.limit>2)return null;
   const {candidates,rem}=s, n=candidates.length,old=p.reduce((x,y)=>x|y,0);
   const obligations=[];
   for(let i=0;i<n;i++){
     const x=candidates[i];
     if(!fullOnly||(old|x)===4095)obligations.push(i);
     if(s.limit<2)continue;
     for(let j=i+1;j<n;j++){
       const y=candidates[j];
       if(COST[POP[x]]+COST[POP[y]]>rem||POP[x&y]>1)continue;
       if(!fullOnly||(old|x|y)===4095)obligations.push(n+i*n+j);
     }
   }
   let remaining=obligations, colorable=false, tested=0;
   const tape=[];
   let passed=allOldColors(p,(colors)=>{
     colorable=true;tested++;
     const masks=Array(5).fill(0);p.forEach((v,j)=>masks[colors[j]]|=v);
     const avail=candidates.map(x=>masks.reduce((v,u,j)=>v|((x&u)?0:1<<j),0));
     const next=[];
     for (const t of remaining){
       if(t<n){if(!avail[t])next.push(t);continue}
       const code=t-n,i=Math.floor(code/n),j=code-i*n,a=avail[i],b=avail[j];
       if(!a||!b||(a===b&&!(a&(a-1))&&(candidates[i]&candidates[j])))next.push(t);
     }
     if(next.length<remaining.length||!remaining.length&&!tape.length)tape.push([...colors]);
     remaining=next;return remaining.length===0;
   });
   return {passed,colorable,tested,tape:passed?tape:null,total:obligations.length,
           missing:remaining.length,uncovered:remaining};
}
function adaptiveSweep(models, strong, fullOnly) {
 const out={initial:models.length, parentsTried:0,accepted:0,notColorable:0,failed:0,oldColorings:0,numberOfCertifiedExtensions:0,
   tables:0,maxTablesPerParent:0,nonterminal:0,byLimit:{},examples:[]};
 const positive=[];
 for(let i=0;i<models.length;i++){
   if(strong[i])continue;
   const p=models[i], spec=availableFuture(p);if(spec.limit>2)continue;
   const check=coverAtMostTwo(p,spec,fullOnly);
   out.parentsTried++;out.oldColorings+=check.tested;
   if(!check.passed){if(check.colorable)out.failed++;else out.notColorable++;continue}
   out.accepted++;if(check.total)out.nonterminal++;
   out.byLimit[spec.limit]=(out.byLimit[spec.limit]||0)+1;
   out.numberOfCertifiedExtensions+=check.total;out.tables+=check.tape.length;
   out.maxTablesPerParent=Math.max(out.maxTablesPerParent,check.tape.length);
   if(out.examples.length<4&&check.tape.length>1)out.examples.push({index:i,rows:p,limit:spec.limit,patterns:check.total,tables:check.tape.length});
   positive.push([i,check.tape]);
 }
 return {stats:out,positive};
}

function tailKeys(p,uncovered,candidates){const groups=new Map();for(let v=0;v<12;v++){let type=0;for(let i=0;i<p.length;i++)type|=((p[i]>>>v)&1)<<i;if(!groups.has(type))groups.set(type,[]);groups.get(type).push(v)}const parts=[...groups.values()];function normal(x,y){let nx=0,ny=0;for(const sites of parts){let counts=[0,0,0,0];for(const v of sites)counts[((x>>>v)&1)|(((y>>>v)&1)<<1)]++;let j=0;for(let s=0;s<4;s++)for(let i=0;i<counts[s];i++,j++){nx|=(s&1)<<sites[j];ny|=((s>>>1)&1)<<sites[j]}}return nx*4096+ny}let ones=new Set(),twos=new Set(),raw1=0,raw2=0;const n=candidates.length;for(const t of uncovered){if(t<n){ones.add(normal(candidates[t],0));raw1++}else{const k=t-n,i=Math.floor(k/n),j=k%n;twos.add(Math.min(normal(candidates[i],candidates[j]),normal(candidates[j],candidates[i])));raw2++}}return {single:[...ones].map(k=>k>>>12),double:[...twos].map(k=>[k>>>12,k%4096]),raw1,raw2}}
export { availableFuture, allOldColors, hallProof, sweep, coverAtMostTwo, adaptiveSweep, tailKeys };
