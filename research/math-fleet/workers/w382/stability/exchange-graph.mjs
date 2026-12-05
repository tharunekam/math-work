// Enumerate physical exchange neighbours by hitting the three-positive obstructions.
import {readFileSync,writeFileSync} from "node:fs";
const initial=JSON.parse(readFileSync(new URL("./complement-33.json",import.meta.url))).witness;
function explore(seeds,radius,limit){
  const board=Array.from({length:90},(_,i)=>i), bits=board.map(i=>1n<<BigInt(i));
  const rows=[];for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];rows.push({id:rows.length,sites,mask:sites.reduce((v,i)=>v|bits[i],0n)});
  }
  const word=sites=>sites.reduce((v,i)=>v|bits[i],0n),coords=m=>board.filter(i=>!!(bits[i]&m));
  function neighbours(M){
    const w=coords(M),outside=board.filter(i=>!(bits[i]&M));
    if(w.length!==40||rows.some(r=>(r.mask&M)===r.mask))throw Error("invalid 40-set");
    const triples=board.map(()=>[]),mixed=[];
    for(const r of rows){
      const absent=r.sites.filter(i=>!(M&bits[i]));
      if(absent.length===1)triples[absent[0]].push(r);
      else mixed.push(r);
    }
    const candidates=new Map(),minima=[];
    for(const y of outside){
      const hits=new Set();let search=0;
      function hit(gone,n){
        search++;const pending=triples[y].find(r=>!(r.mask&gone));
        if(!pending){hits.add(gone);return;}
        if(n===radius)return;
        for(const x of pending.sites)if(x!==y)hit(gone|bits[x],n+1);
      }
      hit(0n,0);
      const ranked=[...hits].map(h=>[h,coords(h)]).sort((a,b)=>a[1].length-b[1].length);
      const minimal=[];
      for(const [h,ss] of ranked)if(!minimal.some(([m])=>(m&h)===m))minimal.push([h,ss]);
      minima.push([y,minimal.length,search]);
      const eligible=new Set();
      for(const [h,ss] of minimal){
        const rest=w.filter(x=>!(h&bits[x]));
        function extend(i,mask,n){
          eligible.add(mask);if(n===radius)return;
          for(let j=i;j<rest.length;j++)extend(j+1,mask|bits[rest[j]],n+1);
        }
        extend(0,h,ss.length);
      }
      for(const gone of eligible){
        if(!candidates.has(gone))candidates.set(gone,[]);
        candidates.get(gone).push(y);
      }
    }
    const neighbors=new Set(),larger=new Set();let classified=0;
    for(const [gone,ys] of candidates){
      const deficit=coords(gone).length;if(ys.length<deficit)continue;
      const left=M^gone,available=left|word(ys);
      const relevant=mixed.filter(r=>(available&r.mask)===r.mask);
      function add(j,mask,n){
        if(n===deficit&&n>0)neighbors.add(mask);
        if(n===deficit+1){larger.add(mask);return;}
        for(let k=j;k<ys.length;k++){
          const trial=mask|bits[ys[k]];
          if(!relevant.some(r=>(r.mask&trial)===r.mask))add(k+1,trial,n+1);
        }
      }
      add(0,left,0);classified++;
    }
    return {neighbors:[...neighbors].sort((a,b)=>a<b?-1:1),larger:[...larger],candidate_deletions:candidates.size,checked_groups:classified,minima};
  }
  const work=[],known=new Set(),classes=[];
  function insert(m){if(!known.has(m)){known.add(m);work.push(m);}}
  for(const s of seeds)insert(word(s));
  for(let i=0;i<work.length&&i<limit;i++){
    const m=work[i],n=neighbours(m);
    for(const v of n.neighbors)insert(v);
    classes.push({center:String(m),neighbours:n.neighbors.map(String),larger:n.larger.map(String),candidate_deletions:n.candidate_deletions,checked_groups:n.checked_groups});
  }
  return {radius,seed_masks:seeds.map(s=>String(word(s))),processed:classes.length,discovered:known.size,component_complete:classes.length===known.size,classes};
}
const radius=Number(process.argv[2]),limit=Number(process.argv[3]),output=process.argv[4];
if(!Number.isInteger(radius)||radius<1||radius>5||!Number.isInteger(limit)||limit<1||!output)throw Error("usage: node exchange-graph.mjs RADIUS LIMIT OUTPUT.json [SEED.json]");
const seeds=process.argv[5]?JSON.parse(readFileSync(process.argv[5])):[initial];
const result=explore(seeds,radius,limit);
writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({radius,processed:result.processed,discovered:result.discovered,component_complete:result.component_complete}));