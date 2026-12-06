function signedProgressions(n){
 const rows=[],seen=new Set();
 for(let d=1;3*d<2*n;d++)for(let a=1;a+3*d<=2*n;a++){
  const row=[a,a+d,a+2*d,a+3*d].map(x=>x<=n?x:x-2*n-1);
  if(row.some(x=>row.includes(-x)))continue;
  row.sort((x,y)=>Math.abs(x)-Math.abs(y));const key=row.join(',');
  if(!seen.has(key)){seen.add(key);rows.push({row,a,d});}
 }
 return rows;
}
function coreSolver(n,physical){
 const pos=Array.from({length:n+1},()=>[]),neg=Array.from({length:n+1},()=>[]);
 const masks=physical.map(e=>e.row.reduce((s,x)=>s|(1n<<BigInt(Math.abs(x)-1)),0n));
 const rows=physical.map(x=>x.row);
 rows.forEach((row,j)=>row.forEach(s=>(s>0?pos:neg)[Math.abs(s)].push(j)));
 return function solve(allowed,proof=false){
  const val=new Int8Array(n+1),off=new Uint8Array(rows.length),rem=new Uint8Array(rows.length);
  const trail=[],units=[],weight=new Uint16Array(n+1),used=[];
  for(let j=0;j<rows.length;j++){if((masks[j]&allowed)===masks[j]){rem[j]=4;for(const s of rows[j])weight[Math.abs(s)]++;}else off[j]=1;}
  for(let i=1;i<=n;i++)if(weight[i])used.push(i);
  function assign(s){const i=Math.abs(s);val[i]=Math.sign(s);trail.push(s);const bad=s>0?pos[i]:neg[i],good=s>0?neg[i]:pos[i];
   for(const j of good)off[j]++;
   let clash=-1;for(const j of bad){rem[j]--;if(!off[j]){if(!rem[j])clash=j;else if(rem[j]===1)units.push(j);}}return clash;
  }
  function undo(at){while(trail.length>at){const s=trail.pop(),i=Math.abs(s);val[i]=0;const bad=s>0?pos[i]:neg[i],good=s>0?neg[i]:pos[i];for(const j of good)off[j]--;for(const j of bad)rem[j]++;}}
  function branch(next){
   const old=trail.length;units.length=0;const chain=[];let clash=next?assign(next):-1;
   while(clash<0&&units.length){const j=units.pop();if(off[j]||rem[j]!==1)continue;
    const last=rows[j].find(x=>!val[Math.abs(x)]);if(!last)throw Error("Missing unit");
    if(proof)chain.push([j,-last]);clash=assign(-last);}
   if(clash>=0){undo(old);return proof?{chain,clash}:false;}
   let best=0,score=0;for(const i of used)if(!val[i]&&weight[i]>score){best=i;score=weight[i];}
   if(!best){undo(old);return true;}
   const yes=branch(best);if(yes===true){undo(old);return true;}
   const no=branch(-best);undo(old);if(no===true)return true;
   return proof?{chain,split:best,yes,no}:false;
  }
  return branch(0);
 };
}
function fourHoles(){
 const H=[];for(let a=0;a<42;a++)for(let b=a+1;b<43;b++)for(let c=b+1;c<44;c++)for(let d=c+1;d<45;d++)H.push([a,b,c,d]);return H;
}
function randomCores(holes,solver,limit=320,seed=246813579){
 const bits=Array.from({length:45},(_,i)=>1n<<BigInt(i)),full=(1n<<45n)-1n;
 const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 let todo=holes.map(h=>h.reduce((s,i)=>s|bits[i],0n)),cores=[];
 while(todo.length&&cores.length<limit){const h=todo[next()%todo.length];let m=full^h;
  const order=Array.from({length:45},(_,i)=>i);for(let j=44;j>0;j--){const k=next()%(j+1);[order[j],order[k]]=[order[k],order[j]];}
  if(solver(m)===true)throw Error('Unexpected coloring');
  for(const i of order)if(m&bits[i]){const q=m^bits[i];if(solver(q)!==true)m=q;}
  cores.push(bits.map((b,i)=>m&b?i+1:0).filter(Boolean));todo=todo.filter(v=>!!(v&m));
 }
 return cores;
}
function targetedCores(H,solver){
 const bits=Array.from({length:45},(_,i)=>1n<<BigInt(i)),full=(1n<<45n)-1n;let todo=H.slice(),cores=[];
 while(todo.length){const seed=todo[todo.length>>1];let allow=full;const state=new Uint8Array(45),scores=new Uint32Array(45);
  for(const i of seed){allow^=bits[i];state[i]=1;}
  if(solver(allow)===true)throw Error("Unexpected starting coloring");
  for(let k=0;k<41;k++){scores.fill(0);for(const h of todo){let rem=0,blocked=false;for(const v of h)if(state[v]===2){blocked=true;break;}else if(!state[v])rem++;
   if(blocked||!rem)continue;const w=rem===1?100000:rem===2?200:rem===3?5:1;for(const v of h)if(!state[v])scores[v]+=w;}
   let best=-1;for(let i=0;i<45;i++)if(!state[i]&&(best<0||scores[i]>scores[best]))best=i;if(best<0||!scores[best])break;
   const next=allow^bits[best];if(solver(next)===true)state[best]=2;else{state[best]=1;allow=next;}
  }
  const core=bits.map((_,i)=>i+1).filter(i=>state[i-1]!==1);cores.push(core);const old=todo.length;todo=todo.filter(h=>h.some(x=>state[x]!==1));if(todo.length===old)throw Error('Stalled');
 }
 return cores;
}
function uncovered(H,cores){const sets=cores.map(c=>new Set(c));return H.filter(h=>!sets.some(c=>h.every(i=>!c.has(i+1))));}

export {signedProgressions,coreSolver,fourHoles,randomCores,targetedCores,uncovered};
