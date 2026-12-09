const classify = ()=>{const n=8,pop=Array(256).fill(0);for(let i=1;i<256;i++)pop[i]=pop[i>>1]+(i&1);
const isPair=(i,j)=>i<3||j<3||(Math.abs(i-j)===1||Math.abs(i-j)===4);
const edges=[],adj=[];for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(isPair(i,j)){edges.push([i,j]);}
for(let i=0;i<edges.length;i++)adj.push([]);
const choices=[];for(let m=1;m<256;m++){if(pop[m]<2)continue;let bits=0;for(let e=0;e<edges.length;e++){const [i,j]=edges[e];if((m>>i&1)&&(m>>j&1))bits|=1<<e;}let count=0;for(let x=bits;x;x&=x-1)count++;if(count!==pop[m]*(pop[m]-1)/2)continue;const c={m,bits};choices.push(c);for(let e=0;e<edges.length;e++)if(bits>>e&1)adj[e].push(c);}
const deg=Array(n).fill(0),hist={},incidence={},witnesses={},states={nodes:0,leaves:0,degree_over5:0,impossible_minimum_support:0,cost_over23:0,within_size_and_loss:0,exact13_and_cost:0};
function dfs(left,count){states.nodes++;if(left){let opts=null;for(let v=left;v;v&=v-1){let i=31-Math.clz32(v&-v);const cur=adj[i].filter(c=>(left&c.bits)===c.bits);if(!opts||cur.length<opts.length)opts=cur;}
  for(const c of opts){let bad=false;for(let i=0;i<n;i++)if(c.m>>i&1)if(++deg[i]>5)bad=true;
    if(!bad)dfs(left^c.bits,count+1);else states.degree_over5++;
    for(let i=0;i<n;i++)if(c.m>>i&1)--deg[i];}return;}
  states.leaves++;const base=deg.map(z=>Math.max(3,z));const minPts=count+base.reduce((s,z,i)=>s+z-deg[i],0);const cost=base.reduce((s,z)=>s+z*(z-1)/2-1,0);hist[minPts+','+cost]=(hist[minPts+','+cost]||0)+1;
  if(minPts>13){states.impossible_minimum_support++;return;}
  if(cost>23){states.cost_over23++;return;}states.within_size_and_loss++;
  const explore=(i,ex,loss)=>{if(i===8){const pts=minPts+ex;incidence[pts]=(incidence[pts]||0)+1;if(pts===13)states.exact13_and_cost++;return;}for(let s=base[i];s<=5;s++){let total=loss+(s*(s-1)-base[i]*(base[i]-1))/2;if(total<=23)explore(i+1,ex+s-base[i],total);}};explore(0,0,cost);}
dfs((1<<edges.length)-1,0);return {vertices:n,edges:edges.length,allowed_point_cliques:choices.length,states,hist,feasible_support:incidence}};
console.log(JSON.stringify(classify(),null,2));
