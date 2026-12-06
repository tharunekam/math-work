"use strict";
function geometricInput(){
const n=5,N=32,edge=(x,i)=>1+16*i+(x%2**i)+(Math.floor(x/2**(i+1))*2**i);
const initial=[],why=[],squares=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
  const e=[edge(x,i),edge(x,j),edge(x^(1<<i),j),edge(x^(1<<j),i)];
  squares.push({x,i,j,e});
  for(let w=0;w<16;w++){
    const b=e.map((_,k)=>(w>>k)&1),s=b.reduce((a,v)=>a+v,0);
    if(s===0 || s===3 || (s===2&&b[0]===b[3]))continue;
    initial.push(e.map((z,k)=>b[k]?-z:z));why.push({s:squares.length-1,w});
  }
}
for(let i=0;i<n;i++){
  initial.push([(i<3?1:-1)*edge(0,i)]);why.push({root:i});
}
for(let i=0;i<3;i++)for(let j=3;j<5;j++)for(const [x,a]of [[1<<i,j],[1<<j,i]]){
  initial.push([edge(x,a)]);why.push({far:[x,a]});
}
return {initial,why,squares};
}
function getProof(initial) {
  const cs=initial.map(c=>c.slice()),learned=[],v=new Int8Array(81),level=new Int16Array(81),
    reason=new Int32Array(81).fill(-1),trail=[],base=[],weight=Array(81).fill(0);
  let conflicts=0,decisions=0,increment=1;
  function assign(l,r){const x=Math.abs(l);v[x]=Math.sign(l);level[x]=base.length;reason[x]=r;trail.push(l);}
  function propagate(){
    for(;;){let changed=false;
      for(let k=0;k<cs.length;k++){let free=0,last=0,hit=false;
        for(let l of cs[k]){if(v[Math.abs(l)]===Math.sign(l)){hit=true;break;}if(!v[Math.abs(l)]){free++;last=l;}}
        if(hit)continue;if(!free)return k;if(free===1){assign(last,k);changed=true;}}
      if(!changed)return -1;
    }
  }
  function analysis(r){
    const chosen=new Set(cs[r]);
    while(Array.from(chosen).filter(l=>level[Math.abs(l)]===base.length).length>1){
      let n=trail.length-1;while(!chosen.has(-trail[n]))n--;
      const sign=trail[n],k=reason[Math.abs(sign)];
      if(k<0)throw Error("no implication reason");
      chosen.delete(-sign);for(const l of cs[k])if(l!==sign)chosen.add(l);
    }
    return Array.from(chosen);
  }
  function proofOf(c){
    const as=new Int8Array(81),by=new Int32Array(81).fill(-1),steps=[];
    for(const l of c)as[Math.abs(l)]=-Math.sign(l);
    for(;;){let changed=false;
      for(let k=0;k<cs.length;k++){
        if(cs[k].some(l=>as[Math.abs(l)]===Math.sign(l)))continue;
        const free=cs[k].filter(l=>!as[Math.abs(l)]);
        if(free.length>1)continue;
        const deps=cs[k].map(l=>by[Math.abs(l)]).filter(i=>i>=0),idx=steps.push({k,deps})-1;
        if(!free.length){const used=new Set();function visit(a){if(!used.has(a)){used.add(a);steps[a].deps.forEach(visit);}}visit(idx);return steps.filter((x,i)=>used.has(i)).map(x=>x.k);}
        as[Math.abs(free[0])]=Math.sign(free[0]);by[Math.abs(free[0])]=idx;changed=true;
      }
      if(!changed)throw Error("learned clause not RUP");
    }
  }
  for(;;){
    const r=propagate();
    if(r>=0){if(++conflicts>5000)throw Error("large CDCL");
      const c=base.length?analysis(r):[],rs=proofOf(c);cs.push(c);learned.push({c,reasons:rs});
      if(!c.length)break;
      const levels=c.map(l=>level[Math.abs(l)]).sort((a,b)=>b-a);
      for(const l of c)weight[Math.abs(l)]+=increment;increment*=1.05;
      const target=levels[1]||0;
      while(base.length>target){const bound=base.pop();while(trail.length>bound){const x=Math.abs(trail.pop());v[x]=0;level[x]=0;reason[x]=-1;}}
    } else{
      let top=0,score=-1;const f=Array(81).fill(0);
      for(const c of cs)if(!c.some(l=>v[Math.abs(l)]===Math.sign(l))){
        const free=c.filter(l=>!v[Math.abs(l)]);for(let l of free)f[Math.abs(l)]+=1/2**free.length;
      }
      for(let x=1;x<=80;x++)if(!v[x]&&f[x]&&score<weight[x]+f[x]){score=weight[x]+f[x];top=x;}
      if(!top)throw Error("SAT");
      base.push(trail.length);assign(-top,-1);decisions++;
    }
  }
  const used=new Set();function mark(k){if(k<initial.length||used.has(k))return;used.add(k);learned[k-initial.length].reasons.forEach(mark);}
  mark(cs.length-1);
  return {conflicts,decisions,proof:learned.map((s,i)=>({...s,id:initial.length+i})).filter(s=>used.has(s.id))};
}

function verify(k,msg){if(!k)throw Error(msg);}
const data=geometricInput(),cdcl=getProof(data.initial);
const table=new Map(data.initial.map((c,i)=>[i,c]));
let reasonLinks=0,longest=0,unitIntroductions=0;
for(const step of cdcl.proof){
  const marked=new Set(step.c.map(l=>-l));let contradiction=false;
  for(let idx=0;idx<step.reasons.length;idx++){
    const reason=table.get(step.reasons[idx]);verify(!!reason,"unavailable reason");
    const live=reason.filter(l=>!marked.has(-l));
    if(!live.length){
      verify(idx===step.reasons.length-1,"premature conflict");contradiction=true;
    }else{
      verify(live.length===1 && !marked.has(live[0]),"nonunit reason");
      marked.add(live[0]);unitIntroductions++;
    }
    reasonLinks++;
  }
  verify(contradiction,"missing conflict");table.set(step.id,step.c);
  longest=Math.max(longest,step.reasons.length);
}
verify(cdcl.proof[cdcl.proof.length-1].c.length===0,"empty conclusion");
let endpoints=0,patternCounts=0;
const allEdges=Array.from({length:80},(_,e)=>{
  const i=Math.floor(e/16),low=e%16,x=low%(2**i)+Math.floor(low/(2**i))*2**(i+1);
  return [x,x^(1<<i)];
});
for(const s of data.squares){
  const a=s.x,b=a^(1<<s.i),c=a^(1<<s.j),d=b^(1<<s.j);
  const expected=[[a,b],[a,c],[b,d],[c,d]];
  s.e.forEach((e,i)=>{verify(allEdges[e-1].join()===expected[i].join(),"physical face");endpoints++;});
  for(let w=0;w<16;w++){
    const e=s.e.map((_,k)=>(w>>k)&1),h=e.reduce((a,b)=>a+b,0);
    const geometric=h===1||h===4||(h===2&&e[0]!==e[3]);
    const found=data.why.some(x=>x.s===data.squares.indexOf(s)&&x.w===w);
    verify(found===geometric,"all forbidden physical patterns");patternCounts++;
  }
}
const initialCited=new Set(cdcl.proof.flatMap(s=>s.reasons).filter(k=>k<data.initial.length));
let rootUnits=0,farUnits=0;
for(let k=0;k<data.why.length;k++){
  const z=data.why[k],e=data.initial[k];
  if(z.root!==undefined){
    const i=z.root;verify(allEdges[Math.abs(e[0])-1].join()===[0,1<<i].join()&&(e[0]>0)===(i<3),"root edge");rootUnits++;
  }else if(z.far){
    const [x,i]=z.far;verify(e[0]>0&&allEdges[e[0]-1].join()===[x,x^(1<<i)].join(),"far edge");farUnits++;
  }
}
console.log(JSON.stringify({faces:data.squares.length,edgeSlots:allEdges.length,endpoints,patternCounts,rootUnits,farUnits,
  inputClauses:data.initial.length,citedClauses:initialCited.size,cdclConflicts:cdcl.conflicts,decisions:cdcl.decisions,
  keptDeductions:cdcl.proof.length,reasonLinks,unitIntroductions,longest},null,2));
