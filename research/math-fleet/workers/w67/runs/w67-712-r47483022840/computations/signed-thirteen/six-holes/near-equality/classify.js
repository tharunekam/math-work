function enumerateSixHoleNearEquality(){
 const families=[
  {name:"K1,3 plus three K2",edges:[[0,1],[0,2],[0,3],[4,5],[6,7],[8,9]],s:[2,0,0,0,0,0,0,0,0,0]},
  {name:"P4 plus three K2",edges:[[2,0],[0,1],[1,3],[4,5],[6,7],[8,9]],s:[1,1,0,0,0,0,0,0,0,0]},
  {name:"two P3 plus two K2",edges:[[0,2],[0,3],[1,4],[1,5],[6,7],[8,9]],s:[1,1,0,0,0,0,0,0,0,0]},
  {name:"double edge plus four K2",edges:[[0,1],[0,1],[2,3],[4,5],[6,7],[8,9]],s:[1,1,0,0,0,0,0,0,0,0]}
 ];
 const permutations=[];
 function permute(seq,rest){if(!rest.length){permutations.push(seq);return;}for(let i=0;i<rest.length;i++)permute(seq.concat(rest[i]),rest.filter((_,j)=>i!==j));}
 permute([],[0,1,2,3,4,5]);
 const counts=[],roster=[];
 for(const family of families){
  const colours=Array(6),left=[2,2,2],unique=new Map();let valid=0;
  function insert(i){
   if(i<6){for(let c=0;c<3;c++){
     if(!left[c])continue;
     let collision=false;
     for(let j=0;j<i;j++)if(colours[j]===c&&family.edges[j].some(v=>family.edges[i].includes(v)))collision=true;
     if(collision)continue;
     left[c]--;colours[i]=c;insert(i+1);left[c]++;
   }return;}
   valid++;
   const sig=Array(13).fill(0);
   for(let e=0;e<6;e++){const [a,b]=family.edges[e];sig[a]|=1<<e;sig[b]|=1<<e;sig[10+colours[e]]|=1<<e;}
   const s=family.s.concat([0,0,0]),special=s.filter(v=>v>0).length;
   let best=null,bestSignature=null;
   for(const p of permutations){
    const word=sig.map(mask=>p.reduce((ans,dst,bit)=>ans|((mask>>bit&1)<<dst),0));
    const sorted=word.filter((_,v)=>s[v]>0).sort((a,b)=>a-b).concat(word.filter((_,v)=>s[v]===0).sort((a,b)=>a-b));
    const key=sorted.map(k=>String(k).padStart(2,"0")).join("-");
    if(best===null||key<best){best=key;bestSignature=sorted;}
   }
   if(unique.has(best))return;
   const holes=Array.from({length:6},(_,k)=>bestSignature.reduce((m,w,v)=>m|((w>>k&1)<<v),0));
   unique.set(best,{family:family.name,special_count:special,hole_count:6,signatures:bestSignature,holes,canonical_key:best,sample_edge_colours:colours.slice()});
  }
  insert(0);
  counts.push({family:family.name,proper_colourings:valid,canonical:unique.size});
  roster.push(...unique.values());
 }
 roster.sort((a,b)=>a.special_count-b.special_count||a.canonical_key.localeCompare(b.canonical_key));
 if(new Set(roster.map(r=>r.special_count+"|"+r.canonical_key)).size!==roster.length)throw Error("overlapping underlying families");
 const totals=roster.map((row,index)=>({...row,near_equality_index:index}));
 return {families:counts,canonical_types:totals.length,roster:totals};
}
module.exports=enumerateSixHoleNearEquality;
