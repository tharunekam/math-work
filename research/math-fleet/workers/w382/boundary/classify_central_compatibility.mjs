/** Classify the physical central window by its minimal obstructions and maximal attainable subsets. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {makeCoreOracle} from './check_sparse_cores.mjs';
import {exactCap23} from './raw_split.mjs';

function centralClassification(width, search, demand = 20) {
  const size=2**width, universe=size-1, free=new Uint8Array(size), reachable=new Int32Array(size);
  const minimal=[], examples=[], stateCounts={positive:0,negative:0},counts={};
  for(let w=0;w<size;w++){
    let ok=true;for(let d=1;3*d<width;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){ok=false;break;}
    free[w]=Number(ok);
  }
  function mark(left){
    const id=examples.length+1, west=BigInt(left), edges=new Set();
    if(west.toString(2).replaceAll('0','').length!==demand)throw Error('physical left count');
    for(let a=0;a<45;a++)for(let d=1;a+3*d<45+width;d++){
      const pts=[a,a+d,a+2*d,a+3*d];
      if(pts[3]<45||!pts.filter(p=>p<45).every(p=>west&(1n<<BigInt(p))))continue;
      edges.add(pts.filter(p=>p>=45).reduce((s,p)=>s+2**(p-45),0));
    }
    const singles=[...edges].filter(w=>(w&(w-1))===0).reduce((s,x)=>s|x,0);
    const constraints=[...edges].filter(w=>!(w&singles));
    const allowed=universe^singles;
    let gained=0;
    for(let w=allowed;;w=(w-1)&allowed){
      if(free[w]&&reachable[w]===0&&!constraints.some(e=>(w&e)===e)){reachable[w]=id;gained++;}
      if(!w)break;
    }
    if(!gained)throw Error('a new witness covers no patterns');
    examples.push({left,assigned:gained});
  }
  const order=Array.from({length:width+1},()=>[]);
  for(let w=0;w<size;w++)if(free[w])order[w.toString(2).replaceAll('0','').length].push(w);
  for(const group of order)for(const w of group){
    if(reachable[w]!==0)continue;
    let implied=false;
    for(let bits=w;bits;bits&=bits-1){const k=bits&-bits;if(reachable[w^k]<0){implied=true;break;}}
    if(implied){reachable[w]=-1;continue;}
    const result=search(w);
    if(result.left!==null){stateCounts.positive+=result.nodes;mark(result.left);if(reachable[w]<=0)throw Error('missing actual witness');continue;}
    stateCounts.negative+=result.nodes;
    const necessity=[];for(let bits=w;bits;bits&=bits-1){const b=bits&-bits;const id=reachable[w^b];if(id<=0)throw Error('nonminimal core');necessity.push([31-Math.clz32(b),examples[id-1].left]);}
    minimal.push({core:w,nodes:result.nodes,necessity});reachable[w]=-1;
  }
  const maximal=[];
  for(let w=0;w<size;w++)if(free[w]){
    const k=w.toString(2).replaceAll('0','').length;
    if(!counts[k])counts[k]={all:0,compatible:0,excluded:0};
    counts[k].all++;
    if(reachable[w]<0){counts[k].excluded++;continue;}
    if(reachable[w]===0)throw Error('unclassified mask');
    counts[k].compatible++;
    let enlarge=false;for(let bits=universe^w;bits;bits&=bits-1)if(reachable[w|(bits&-bits)]>0){enlarge=true;break;}
    if(!enlarge)maximal.push({word:w,left:examples[reachable[w]-1].left});
  }
  return {width,left_demand:demand,counts,minimal,maximal,examples,state_counts:stateCounts};
}

export {centralClassification};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const width=Number(process.argv[2]);
  if(!Number.isInteger(width)||width<1||width>20)throw Error('expected width 1 through 20');
  const demand = Number(process.argv[3] ?? 20);
  assert(Number.isInteger(demand) && demand >= 1 && demand <= 45);
  const search = makeCoreOracle(exactCap23().subarray(0, 2**20), demand);
  const result = centralClassification(width, search, demand);
  const filename = demand === 20 ? width+'.json' : width+'-demand-'+demand+'.json';
  const expected=JSON.parse(readFileSync(new URL('matrix/central-compatibility/'+filename,import.meta.url)));
  assert.deepEqual(result,expected);
  console.log(JSON.stringify({width,counts:result.counts,minimal:result.minimal.length,maximal:result.maximal.length}));
}
