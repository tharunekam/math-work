import {readFileSync} from 'node:fs';

function auditDiameterGraph(models, graph, limits={}) {
  const marked=1+Math.max(...graph.flat()), coreSize=11-marked;
  if(coreSize<3)throw Error('Fewer than three common fixed vertices');
  const sequence=n=>Array.from({length:n},(_,i)=>i);
  const permutations=xs=>xs.length?xs.flatMap((v,i)=>permutations(xs.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]];
  const combinations=(n,k)=>{const out=[];function add(start,p){if(p.length===k){out.push(p);return;}for(let i=start;i<=n-k+p.length;i++)add(i+1,[...p,i]);}add(0,[]);return out;};
  const allowedFive=new Set;
  const smallOrders=permutations(sequence(5));
  for(const w of models[5]){let z=0;const mat=sequence(5).map(()=>Array(5).fill(-1));for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)mat[i][j]=mat[j][i]=+w[z++];for(const order of smallOrders)allowedFive.add(normalized(mat,order));}
  function normalized(mat,indices){let code=0,used=0;const names=[-1,-1,-1,-1,-1];for(let a=0;a<indices.length;a++)for(let b=a+1;b<indices.length;b++){const c=mat[indices[a]][indices[b]];if(c<0)return -1;if(names[c]===-1)names[c]=used++;if(used>4)return -1;code=5*code+names[c];}return code;}
  const fives=combinations(11,5);
  const memo=new Uint8Array(5**10);
  const smallPairs=combinations(5,2);
  function admissible(raw, code){
    if(memo[code])return memo[code]===1;
    const table=Array.from({length:5},()=>Array(5).fill(-1));
    smallPairs.forEach(([i,j],k)=>{table[i][j]=table[j][i]=raw[k];});
    const q=normalized(table,[0,1,2,3,4]);
    if(q>=0&&!allowedFive.has(q)){memo[code]=2;return false;}
    for(const [a,b] of smallPairs){const rest=[0,1,2,3,4].filter(x=>x!==a&&x!==b);
      if(rest.every(x=>table[a][x]===table[a][rest[0]]&&table[b][x]===table[b][rest[0]])){memo[code]=2;return false;}}
    memo[code]=1;return true;
  }
  const masks=sequence(1<<marked).filter(m=>graph.every(([a,b])=>!(m>>a&1)||!(m>>b&1)));
  const independent=new Set(masks);
  const maximal=masks.filter(m=>sequence(marked).every(i=>((m>>i)&1)||!independent.has(m|1<<i)))
    .map(m=>sequence(marked).filter(i=>(m>>i)&1));
  if(maximal.some(v=>v.length+coreSize>=10))return {reason:'ten four-distance sites',graph,coreSize};
  if(coreSize>7)throw Error('Use the eight-site star certificate for this graph.');
  const corePerm=permutations(sequence(coreSize));
  function catalog(k){
    const n=coreSize+k, maps=new Map(),arrangements=permutations(sequence(k));
    for(const word of models[n]??[]){
      let t=0;const M=sequence(n).map(()=>sequence(n).map(()=>-1));
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)M[i][j]=M[j][i]=+word[t++];
      for(const outside of combinations(n,k)){
        const fixed=sequence(n).filter(i=>!outside.includes(i));
        let best=null,views=[];
        for(const perm of corePerm){
          const order=perm.map(i=>fixed[i]),rename=Array(4).fill(-1);let used=0,key='';
          for(let i=0;i<coreSize;i++)for(let j=i+1;j<coreSize;j++){const c=M[order[i]][order[j]];if(rename[c]===-1)rename[c]=used++;key+=rename[c];}
          if(best===null||key<best){best=key;views=[];}if(key===best)views.push([order,rename,used]);
        }
        if(!maps.has(best))maps.set(best,new Set);
        for(const [order,partial,num] of views)for(const p of permutations([0,1,2,3].slice(num))){
          const relabel=partial.slice();let t=0;
          for(let c=0;c<4;c++)if(relabel[c]===-1)relabel[c]=p[t++];
          const stars=outside.map(v=>order.map(j=>relabel[M[v][j]]).join(''));
          for(const arrangement of arrangements){
            const row=arrangement.map(i=>stars[i]);
            for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)row.push(relabel[M[outside[arrangement[i]]][outside[arrangement[j]]]]);
            maps.get(best).add(row.join('|'));
          }
        }
      }
    }
    return maps;
  }
  const banks=new Map;
  for(const k of new Set(maximal.map(f=>f.length)))banks.set(k,catalog(k));
  const keys=[...banks.values().next().value.keys()].filter(key=>[...banks.values()].every(b=>b.has(key)));
  function fields(vertices){return [...vertices.map(i=>'s'+i),...vertices.flatMap((i,a)=>vertices.slice(a+1).map(j=>i+'-'+j))];}
  const fieldOrder=[],known=new Set,unplaced=maximal.slice();
  while(unplaced.length){
    unplaced.sort((a,b)=>{const x=fields(a),y=fields(b),ox=x.filter(i=>known.has(i)).length,oy=y.filter(i=>known.has(i)).length;
      return known.size?(oy-ox||x.length-y.length):(y.length-x.length);});
    const face=unplaced.shift(),fs=fields(face);
    fieldOrder.push({face,fs,old:fs.map((x,i)=>known.has(x)?i:-1).filter(i=>i>=0),fresh:fs.map((x,i)=>known.has(x)?-1:i).filter(i=>i>=0)});
    fs.forEach(x=>known.add(x));
  }
  const allFields=marked+marked*(marked-1)/2-graph.length;
  if(known.size!==allFields)throw Error('Unassigned unmarked edge');
  const records=[];
  const edgeNo=(a,b)=>11*Math.min(a,b)+Math.max(a,b);
  const stepOf=Array(121).fill(-1);
  function fieldEdges(field){
    if(field[0]==='s'){const v=coreSize+Number(field.slice(1));return sequence(coreSize).map(i=>edgeNo(i,v));}
    const [a,b]=field.split('-').map(Number);return [edgeNo(coreSize+a,coreSize+b)];
  }
  fieldOrder.forEach((st,depth)=>{for(const i of st.fresh)for(const e of fieldEdges(st.fs[i]))stepOf[e]=depth;});
  const due=fieldOrder.map(()=>[]);
  for(const v of fives){const cells=combinations(5,2).map(([i,j])=>edgeNo(v[i],v[j]));const at=Math.max(...cells.map(e=>stepOf[e]));if(at>=0)due[at].push(cells);}
  const raw=Array(10);
  
  for(const core of keys){
    if(limits.only && !limits.only.includes(core))continue;
    const matrix=new Int8Array(121).fill(-1);
    let tick=0;for(let i=0;i<coreSize;i++)for(let j=i+1;j<coreSize;j++)matrix[edgeNo(i,j)]=Number(core[tick++]);
    for(const [i,j] of graph)matrix[edgeNo(coreSize+i,coreSize+j)]=4;
    function validAt(depth){
      for(const cells of due[depth]){
        let key=0;for(let i=0;i<10;i++){const c=matrix[cells[i]];raw[i]=c;key=5*key+c;}
        if(!admissible(raw,key))return false;
      }
      return true;
    }
    const values=new Map;let visited=0,full=0,popular=0,circles=0,possible=0;const examples=new Set();
    const stages=fieldOrder.map(st=>{
      const lookup=new Map;
      for(const text of banks.get(st.face.length).get(core)){const row=text.split('|');const key=st.old.map(i=>row[i]).join('|');if(!lookup.has(key))lookup.set(key,[]);lookup.get(key).push(row);}
      return {...st,lookup,write:st.fresh.map(i=>[i,fieldEdges(st.fs[i])])};
    });
    function finish(){
      full++;
      let t=0;const M=sequence(11).map(()=>Array(11).fill(-1));
      const put=(i,j,c)=>{M[i][j]=M[j][i]=Number(c);};
      for(let i=0;i<coreSize;i++)for(let j=i+1;j<coreSize;j++)put(i,j,core[t++]);
      for(let i=0;i<marked;i++)for(let j=0;j<coreSize;j++)put(coreSize+i,j,values.get('s'+i)[j]);
      for(let i=0;i<marked;i++)for(let j=i+1;j<marked;j++)put(coreSize+i,coreSize+j,values.get(i+'-'+j)??4);
      const counts=Array(5).fill(0);
      for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)counts[M[i][j]]++;
      if(!counts.slice(0,4).every(n=>n>=12))return;
      popular++;
      for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){
        const overlap=Array(25).fill(0);
        for(let v=0;v<11;v++)if(v!==i&&v!==j&&++overlap[5*M[i][v]+M[j][v]]>=3)return;
      }
      circles++;
      for(const vertices of fives){const q=normalized(M,vertices);if(q>=0&&!allowedFive.has(q))return;}
      possible++;
      if(examples.size<3)examples.add(M.flatMap((row,i)=>row.slice(i+1)).join(''));
    }
    function walk(d){
      if(++visited>(limits.steps??1e9))throw Error('Search limit for '+core);
      if(d===stages.length){finish();return;}
      const st=stages[d],key=st.old.map(i=>values.get(st.fs[i])).join('|');
      for(const row of st.lookup.get(key)??[]){
        for(const [i,cells] of st.write){values.set(st.fs[i],row[i]);for(let j=0;j<cells.length;j++)matrix[cells[j]]=Number(row[i][j]);}
        if(validAt(d))walk(d+1);
      }
      for(const i of st.fresh)values.delete(st.fs[i]);
    }
    walk(0);
    records.push({core,visited,full,popular,circles,possible,examples:[...examples]});
  }
  return {graph,coreSize,faces:maximal,keys:keys.length,expanded:records.reduce((s,r)=>s+r.visited,0),full:records.reduce((s,r)=>s+r.full,0),popular:records.reduce((s,r)=>s+r.popular,0),circles:records.reduce((s,r)=>s+r.circles,0),possible:records.reduce((s,r)=>s+r.possible,0),records};
}

const rows = readFileSync(new URL('../models.tsv',import.meta.url),'utf8').trim().split('\n').map(s=>s.split(' '));
const models={};
for (const [,kind,n,word] of rows) if (kind==='K') (models[n]??=[]).push(word);

const classes={
  "4:001111": [
    [
      0,
      3
    ],
    [
      1,
      2
    ],
    [
      1,
      3
    ],
    [
      2,
      3
    ]
  ],
  "2:1/3:111": [
    [
      0,
      1
    ],
    [
      2,
      3
    ],
    [
      2,
      4
    ],
    [
      3,
      4
    ]
  ],
  "4:011110": [
    [
      0,
      2
    ],
    [
      0,
      3
    ],
    [
      1,
      2
    ],
    [
      1,
      3
    ]
  ],
  "5:0001010110": [
    [
      0,
      4
    ],
    [
      1,
      3
    ],
    [
      2,
      3
    ],
    [
      2,
      4
    ]
  ],
  "5:0001001101": [
    [
      0,
      4
    ],
    [
      1,
      4
    ],
    [
      2,
      3
    ],
    [
      3,
      4
    ]
  ],
  "2:1/4:001101": [
    [
      0,
      1
    ],
    [
      2,
      5
    ],
    [
      3,
      4
    ],
    [
      4,
      5
    ]
  ],
  "5:0001001011": [
    [
      0,
      4
    ],
    [
      1,
      4
    ],
    [
      2,
      4
    ],
    [
      3,
      4
    ]
  ],
  "2:1/4:001011": [
    [
      0,
      1
    ],
    [
      2,
      5
    ],
    [
      3,
      5
    ],
    [
      4,
      5
    ]
  ],
  "3:011/3:011": [
    [
      0,
      2
    ],
    [
      1,
      2
    ],
    [
      3,
      5
    ],
    [
      4,
      5
    ]
  ],
  "2:1/2:1/3:011": [
    [
      0,
      1
    ],
    [
      2,
      3
    ],
    [
      4,
      6
    ],
    [
      5,
      6
    ]
  ],
  "2:1/2:1/2:1/2:1": [
    [
      0,
      1
    ],
    [
      2,
      3
    ],
    [
      4,
      5
    ],
    [
      6,
      7
    ]
  ]
};
for(const [name,edges] of Object.entries(classes)){
  const r=auditDiameterGraph(models,edges);
  const result={name,edges,independentTen:r.reason,partialStates:r.expanded,complete:r.full,popular:r.popular,remaining:r.possible??0};
  console.log(JSON.stringify(result));
  if(result.remaining!==0)throw new Error('Unexcluded eleven-site table');
}
