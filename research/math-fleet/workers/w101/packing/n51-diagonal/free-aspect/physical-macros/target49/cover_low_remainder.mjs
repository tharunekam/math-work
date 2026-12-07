// Cover a prespecified low-label residual using any number of geometrically
// validated catalogue squares. Its high-label anchor boards were packed already.
export function coverLowRemainder(idx,hex){
 const goal=BigInt('0x'+hex),outmask=Array.from({length:3},(_,j)=>~Number(goal>>BigInt(32*j)&4294967295n));
 const rows=[],labels=[];for(let r=goal,k=0;r;r>>=1n,k++)if(r&1n)labels.push(k);
 const by=Array.from({length:96},()=>[]),leaf=idx.lookup(goal);
 if(goal===0n||leaf!==undefined)return {goal:hex,status:'WITNESS',chosen:goal?[hex]:[],eligible:null,nodes:1};
 for(let i=0;i<idx.nrows;i++){if((idx.words[0][i]&outmask[0])||(idx.words[1][i]&outmask[1])||(idx.words[2][i]&outmask[2]))continue;
  const m=idx.value(i),j=rows.length;rows.push(m);for(let w=0;w<3;w++)for(let b=idx.words[w][i];b;b=(b^(b&-b))>>>0)by[32*w+31-Math.clz32(b&-b)].push(j);}
 const rank=labels.slice().sort((a,b)=>by[a].length-by[b].length),failed=new Set(),trail=[];let nodes=0,checks=0;
 function solve(need){nodes++;if(!need)return true;
  if(idx.lookup(need)!==undefined){trail.push(need.toString(16));return true;}
  if(failed.has(need))return false;let best=null;
  for(const k of rank){if(!(need&1n<<BigInt(k)))continue;let selected=[];
   for(const j of by[k]){checks++;if((rows[j]&need)===rows[j]){selected.push(j);if(best&&selected.length>=best.length)break;}}
   if(!selected.length){failed.add(need);return false;}if(!best||selected.length<best.length)best=selected;
   if(best.length===1)break;
  }
  for(const j of best){const m=rows[j];trail.push(m.toString(16));if(solve(need^m))return true;trail.pop();}
  failed.add(need);return false;
 }
 const ok=solve(goal);if(ok&&trail.reduce((m,s)=>{const b=BigInt('0x'+s);if(m&b)throw Error('overlap');return m|b;},0n)!==goal)throw Error('Uncovered residue');
 return {goal:hex,status:ok?'WITNESS':'EXHAUSTED',chosen:trail,eligible:rows.length,nodes,checks,unusableLabels:rank.filter(k=>!by[k].length).map(k=>k+1)};
}
