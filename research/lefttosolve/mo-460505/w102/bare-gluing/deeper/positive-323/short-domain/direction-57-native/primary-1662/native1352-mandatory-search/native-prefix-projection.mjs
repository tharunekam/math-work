import {closeNativePrefix} from "./native-prefix-membership.mjs";

/** Return a closed branch or the full class/coordinate evidence for the smallest compulsory native domain. */
export function checkRequiredMark(g,prefix,negative,limit=1) {
  const state=closeNativePrefix(g,prefix);
  if(state.terminal)return {prefix,contradiction:state.terminal};
  const {N,F,tables,plus,opp,rep,roster}=g,{D,inside,truth}=state;
  const fixed=[[7,1352],...prefix],used=new Set(fixed.map(x=>x[0])),fixedTables=fixed.map(([m,r])=>tables.get(8192*m+r));
  if(used.size!==fixed.length)throw Error("the prefix repeats a compulsory mark");
  const on=(mask,k)=>Boolean((mask[Math.floor(k/8)]>>(k%8))&1);
  const short=[];for(let d=1;d<N;d++)if(rep[d]===d&&D[d]===0)short.push(d);
  function compatible(a,b){const common=a.filter(k=>b.some(l=>Math.floor(k/N)===Math.floor(l/N)));
    return (common.length===13&&a.every((k,i)=>k===b[i]))||(common.length<=1&&common.every(k=>k%N===0&&b.includes(k)));}
  function why(cells){if(cells.some(k=>on(negative,k)))return "negative";
    if(cells.some(k=>D[Math.floor(k/N)]>=0&&D[Math.floor(k/N)]!==k%N))return "signed";
    if(fixedTables.some(f=>!compatible(f,cells)))return "vector";
    const sh=[...new Set([...short,...cells.filter(k=>k%N===0).map(k=>Math.floor(k/N))])];
    for(let i=0;i<sh.length;i++)for(let j=0;j<i;j++)if(sh.includes(rep[plus[sh[i]*N+sh[j]]])||sh.includes(rep[plus[sh[i]*N+opp[sh[j]]]]))return "cap";
    return null;}
  const groups=Array.from({length:36},()=>({remaining:[],structural:[],physical:[]})),live=[],wanted=Array.from({length:N},()=>new Set());
  for(const [k,cells] of tables){const mark=k>>13,id=k&8191;if(used.has(mark)||!on(roster,k))continue;
    const reason=why(cells);if(reason){groups[mark].structural.push([id,reason]);continue;}live.push([mark,id,cells]);
    for(const c of cells)wanted[Math.floor(c/N)].add(c%N);}
  const hits=new Map();for(let f=0;f<F;f++){const pos=inside[f],off=f*N;for(let a=1;a<pos.length;a++)for(let b=0;b<a;b++){
    const x=pos[a],y=pos[b],d=rep[plus[x*N+opp[y]]],need=wanted[d],offset=opp[plus[x*N+y]];
    for(const t of need){const z=plus[t*N+offset];if(truth[off+z]!==2)continue;hits.set(d*N+t,[off+x,off+y,off+z]);need.delete(t);}
  }}
  for(const [m,id,cells] of live){const k=cells.find(v=>hits.has(v));if(k===undefined)groups[m].remaining.push(id);else groups[m].physical.push([id,...hits.get(k)]);}
  const ranked=Array.from({length:36},(_,i)=>i).filter(i=>!used.has(i)).sort((a,b)=>groups[a].remaining.length-groups[b].remaining.length||a-b);
  if(!ranked.length)return {prefix,indices_complete:true};
  const proofs=[];for(const mark of ranked.slice(0,limit)){const t=groups[mark],lits=[];
    for(const [,x,y,z] of t.physical)lits.push(2*x,2*y,2*z+1);
    proofs.push({prefix,required:mark,native_original:t.remaining.length+t.structural.length+t.physical.length,remaining:t.remaining.sort((a,b)=>a-b),structural:t.structural,physical:t.physical,prerequisite_steps:state.explain(lits)});
  }
  return {counts:groups.map((x,i)=>used.has(i)?null:x.remaining.length),proofs};
}
