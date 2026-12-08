import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";

// All multiplicities of the diameter matching are allowed in this full-support census.
const mode=process.argv[2],size=25;
if(!["ring","tangent"].includes(mode))throw Error("specify ring or tangent");
const budget=[0,3,3,3,3],V=Array.from({length:25},(_,i)=>i);
const mod=x=>(x%5+5)%5,digit=z=>z%5+5*((z/25|0)%5);
const lane=z=>[z%25/5|0,z/125|0];
const lifts=V.map(d=>V.map(u=>d%5+5*(u%5)+25*((d/5|0)+5*(u/5|0))));
const table=build(mode),plans=cohort(budget,size,mode),nodes={nodes:0};
const out={mode,size,budget,portfolios:plans.broad.palettes,feasiblePortfolios:plans.feasible.length,
 visits:0,minimumCodeFrequency:{},mutableDigits:{},optimisticDeepCounts:Array(26).fill(0)};
for(const {palette} of plans.feasible){
 const allow=new Uint8Array(25);for(const c of palette)allow[c]=1;
 const near=lifts.map((L,d)=>L.filter(w=>(d===0||allow[table[0][w]])&&(d===1||allow[table[1][w]])));
 search(table,mode,palette,mode==="ring"?"any":"nonaffine",nodes,size,null,null,P=>{
  out.visits++;
  const degree=Array.from({length:25},()=>new Uint8Array(size));
  const frequencies=new Uint8Array(25);
  for(let i=0;i<size;i++)for(let j=0;j<i;j++){
   const c=table[P[i]][P[j]];degree[c][i]++;degree[c][j]++;frequencies[c]++;
  }
  const actual=palette.filter(c=>frequencies[c]);
  const minimum=Math.min(...actual.map(c=>frequencies[c]));
  out.minimumCodeFrequency[minimum]=(out.minimumCodeFrequency[minimum]||0)+1;
  const bounds=Array.from({length:25},()=>new Uint16Array(26));
  for(const c of actual){
   const f=frequencies[c];let sum=0;const d=degree[c].sort();
   for(let t=0;t<=25;t++){
    if(t)sum+=d[25-t];
    bounds[c][t]=f+sum+Math.min(f,Math.floor(sum/2),t*(t-1)/2);
   }
  }
  for(let t=0;t<=25;t++){
   const threshold=26+t;const banks=[0,0,0,0,0];let ok=true;
   for(const c of actual){
    const q=Math.floor(bounds[c][t]/threshold);
    if(!q){ok=false;break;}banks[c%5]+=q;
   }
   if(ok&&banks.slice(1).every(q=>q>=2)&&banks.slice(1).reduce((a,q)=>a+Math.min(q,3),0)>=11)
    out.optimisticDeepCounts[t]++;
  }
  const change=[0,0,0,0,0];
  for(let i=0;i<size;i++){
   const p=P[i],d=digit(p),[x,y]=lane(p);let bits=0;
   for(const w of near[d])if(w!==p&&P.every((v,j)=>i===j||allow[table[v][w]])){
    const [u,v]=lane(w);bits|=1<<mod((x-u)**2+2*(y-v)**2);
   }
   for(let h=1;h<=4;h++)if(bits&(1<<h))change[h]++;
  }
  const max=Math.max(...change);
  out.mutableDigits[max]=(out.mutableDigits[max]||0)+1;
 });
}
out.cliqueNodes=nodes.nodes;
console.log(JSON.stringify(out,null,2));
