// A deterministic equality-logic SAT proof of the three-matchings theorem.
const build = () => {
  const pairs = [], ids = new Map(), db = [], tags = [], hints = [];
  const pair = (axis,i,j) => ids.get(axis+':'+Math.min(i,j)+':'+Math.max(i,j));
  for (let axis=0; axis<2; axis++) for (let i=0;i<9;i++) for(let j=i+1;j<9;j++) {
    ids.set(axis+':'+i+':'+j,pairs.length);
    pairs.push([axis,i,j]);
  }
  function add(clause,tag){db.push(clause);tags.push(tag);}
  for(let axis=0;axis<2;axis++)for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++){
    const x=2*pair(axis,i,j),y=2*pair(axis,i,k),z=2*pair(axis,j,k);
    for(const [a,b,c] of [[x,y,z],[x,z,y],[y,z,x]])add([a+1,b+1,c],['trans',a/2,b/2,c/2]);
  }
  for(let axis=0;axis<2;axis++)for(let c=0;c<3;c++)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)
    add([2*pair(axis,3*c+i,3*c+j)+1],['matching',axis,c,i,j]);
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(let pi=0;pi<perms.length;pi++){
    const p=perms[pi];
    add(p.flatMap((j,i)=>[2*pair(0,3*a+i,3*b+j)+1,2*pair(1,3*a+i,3*b+j)+1]), ['different',a,b,pi]);
  }
  for(let a=0;a<3;a++)for(let b=3;b<6;b++)for(let c=6;c<9;c++)
    add([[a,b],[a,c],[b,c]].flatMap(([x,y])=>[2*pair(0,x,y),2*pair(1,x,y)]),['collision',a,b-3,c-6]);
  const base=db.length;
  function propagate(decisions) {
    const val=new Int8Array(72).fill(-1), used=[], reason=new Int32Array(72).fill(-1);
    for(const l of decisions)val[l>>1]=l&1;
    let changed=true;
    while(changed){
      changed=false; let bestScore=Infinity,best=-1;
      for(let i=0;i<db.length;i++){
        let unknown=0,last=-1,good=false;
        for(let l of db[i]){let current=val[l>>1];if(current===(l&1)){good=true;break}if(current<0){unknown++;last=l}}
        if(good)continue;
        if(!unknown){
          const needed=new Set(), assumptions=new Set();
          const back=(j, forced=-1)=>{
            if(needed.has(j))return;
            needed.add(j);
            for(const lit of db[j]){
              const variable=lit>>1;
              if(variable===forced)continue;
              if(reason[variable]>=0)back(reason[variable],variable);
              else assumptions.add((variable<<1)|val[variable]);
            }
          };
          back(i);
          return {conflict:[...used.filter(j=>needed.has(j)),i], clause:decisions.filter(l=>assumptions.has(l)).map(l=>l^1)};
        }
        if(unknown===1){val[last>>1]=last&1;reason[last>>1]=i;used.push(i);changed=true}
        if(i<base&&tags[i][0]==='collision'&&unknown>1&&unknown<bestScore){bestScore=unknown;best=last}
      }
      if(!changed){
        if(best<0)best=val.findIndex(x=>x<0)*2;
        if(best<0)throw Error('satisfying assignment');
        return{branch:best};
      }
    }
  }
  const stats={nodes:0,maxDepth:0};
  function visit(ds){
    stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,ds.length);
    const p=propagate(ds);
    let hs, clause;
    if(p.conflict){hs=p.conflict;clause=p.clause}
    else{
      const left=visit([...ds,p.branch]);
      if(!db[left].includes(p.branch^1))return left;
      const right=visit([...ds,p.branch^1]);
      if(!db[right].includes(p.branch))return right;
      hs=[left,right];
      clause=[...new Set(db[left].filter(l=>l!==(p.branch^1)).concat(db[right].filter(l=>l!==p.branch)))];
    }
    const row=db.length;db.push(clause);hints.push(hs);return row;
  }
  const root=visit([]);
  if(db[root].length!==0)throw Error('Root is not an empty clause');
  const keep=new Set();function walk(i){if(i<base||keep.has(i))return;keep.add(i);hints[i-base].forEach(walk)}walk(root);
  const indices=[...keep].sort((a,b)=>a-b), newId=new Map(indices.map((i,j)=>[i,base+j]));
  return {pairs,db:db.slice(0,base).concat(indices.map(i=>db[i])),tags,hints:indices.map(i=>hints[i-base].map(j=>j<base?j:newId.get(j))),base,stats};
};

function replay(rows, reasons, base) {
  for (let row = base; row < rows.length; row++) {
    const falseLiterals = new Uint8Array(144);
    for (const lit of rows[row]) falseLiterals[lit] = 1;
    let conflict = false;
    for (const index of reasons[row - base]) {
      if (!Number.isInteger(index) || index < 0 || index >= row) throw Error("Forward reference");
      const free = rows[index].filter(lit => !falseLiterals[lit]);
      if (free.length === 0) { conflict = true; break; }
      if (free.length !== 1) throw Error("Non-unit hint in proof row " + row);
      falseLiterals[free[0] ^ 1] = 1;
    }
    if (!conflict) throw Error("Unproved row " + row);
  }
  if (rows.at(-1).length !== 0) throw Error("Missing empty clause");
  return {inputClauses: base, provedClauses: rows.length - base,
    unitAndConflictHints: reasons.reduce((sum, list) => sum + list.length, 0),
    emptyClauseIndex: rows.length - 1};
}

const data = build();
console.log(JSON.stringify(replay(data.db, data.hints, data.base)));
