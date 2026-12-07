import {readFileSync} from 'node:fs';
import {physicalAdj} from './verify-pole-physical-skeleton.mjs';
import {popcount} from './verify-balanced-pentagon-pairs.mjs';

function cyclicColorAudit(mask,graph) {
  const vertices=graph.map((_,i)=>i).filter(i=>(mask>>i)&1)
    .sort((a,b)=>popcount(graph[b]&mask)-popcount(graph[a]&mask)||a-b);
  const color=new Array(graph.length).fill(-1);
  let complete=0, acyclic=0, nodes=0;
  function isAcyclic() {
    const indegree=new Array(graph.length).fill(0),next=Array.from({length:graph.length},()=>[]);
    for(const u of vertices)for(const v of vertices)if(((graph[u]>>v)&1)&&color[v]===(color[u]+1)%3) {
      next[u].push(v);indegree[v]++;
    }
    const todo=vertices.filter(u=>!indegree[u]);let seen=0;
    while(todo.length){const u=todo.pop();seen++;for(const v of next[u])if(!--indegree[v])todo.push(v);}
    return seen===vertices.length;
  }
  function search(k) {
    nodes++;
    if(k===vertices.length){complete++;if(isAcyclic())acyclic++;return;}
    const site=vertices[k];
    for(let c=0;c<(k?3:1);c++)if(vertices.every(v=>color[v]!==c||!((graph[site]>>v)&1))){
      color[site]=c;search(k+1);color[site]=-1;
    }
  }
  search(0);return {mask,proper_colorings_with_first_color_zero:complete,acyclic_colorings:acyclic,search_nodes:nodes};
}

function verifyAdditional(thirteen,packet,graph) {
  const donor=[0,1,3,4,6,8,9,10,11,12,13,14,15], registeredEdges=['0,2','0,3','0,5','0,8','1,3','1,4','1,5','1,8','2,4','2,6','2,9','3,6','3,9','4,7','4,10','5,6','5,10','5,11','6,7','6,12','7,8','7,11','8,9','8,12','9,10','9,11','10,12','11,12'];
  const actual=donor.flatMap((v,i)=>donor.map((u,j)=>j>i && ((graph[v]>>u)&1)?i+','+j:null).filter(Boolean));
  if(actual.join('|')!==registeredEdges.join('|'))throw Error('the original embedded Vega13 adjacency differs from the transfer theorem');
  const F4=Array.from({length:11},(_,i)=>Array.from({length:11},(_,j)=>
    +(Math.abs(i-j)>=4&&Math.abs(i-j)<=7)).reduce((s,v,j)=>s+(v<<j),0));
  const conditionalVertices=Array.from({length:16},(_,i)=>i).filter(i=>(24542>>i)&1);
  function checkMap(mask,map,target,permitted) {
    if(map.length!==16)throw Error('site count');
    for(let i=0;i<16;i++) {
      if(!((mask>>i)&1)) {if(map[i]!==-1)throw Error('assignment outside support');continue;}
      if(!permitted.has(map[i]))throw Error('image site');
      for(let j=0;j<i;j++)if(((mask>>j)&1)&&((graph[i]>>j)&1)&&!((target[map[i]]>>map[j])&1)) {
        throw Error('map loses an edge');
      }
    }
  }
  for(const v of packet.extra_F4_maximal)checkMap(v.mask,v.map,F4,new Set(F4.map((_,i)=>i)));
  for(const v of packet.conditional_24542_maximal)checkMap(v.mask,v.map,graph,new Set(conditionalVertices));
  const obstructions=packet.minimum_both_obstructions,colors=obstructions.map(s=>cyclicColorAudit(s,graph));
  if(colors.some(q=>q.acyclic_colorings!==0) || JSON.stringify(colors)!==JSON.stringify(packet.color_receipts)) {
    throw Error('acyclic three-color obstruction');
  }
  const totals=Array.from({length:17},()=>[0,0,0]),remaining=[];
  let conditional=0;
  for(let mask=0;mask<65536;mask++) {
    const old=thirteen.positive.some(q=>(q.mask&mask)===mask), extra=packet.extra_F4_maximal.some(q=>(q.mask&mask)===mask);
    const noMap=obstructions.some(o=>(mask&o)===o);
    if((old||extra)===noMap)throw Error('combined containment discrepancy');
    if(noMap&&!thirteen.negative.some(o=>(mask&o)===o))throw Error('unverified negative Vega13 restriction');
    totals[popcount(mask)][old?0:extra?1:2]++;
    if(noMap) {
      remaining.push(mask);
      if(packet.conditional_24542_maximal.some(q=>(q.mask&mask)===mask))conditional++;
    }
  }
  const sums=totals.reduce((a,r)=>a.map((v,j)=>v+r[j]),[0,0,0]);
  if(sums.join()!=='65268,152,116'||conditional!==25)throw Error('combined counts');
  return {Vega13:sums[0],additional_Andrasfai:sums[1],either_target:sums[0]+sums[1],neither_target:sums[2],
    minimal_joint_obstructions:obstructions.length,additional_maximal_F4_maps:packet.extra_F4_maximal.length,
    proper_normalized_colorings:colors.reduce((s,r)=>s+r.proper_colorings_with_first_color_zero,0),
    acyclic_colorings:0,conditional_24542_gain:conditional,by_occupied_size:totals};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
console.log(JSON.stringify(verifyAdditional(read('./vega16-to-vega13-support-certificate.json'),
  read('./vega16-andrasfai-additional-certificate.json'),physicalAdj()),null,2));
