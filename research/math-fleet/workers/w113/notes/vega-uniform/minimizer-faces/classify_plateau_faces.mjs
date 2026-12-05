import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function classifyPlateau(rows) {
  const check = (claim, why) => { if (!claim) throw Error(why); };
  const V = Array.from({length:13}, (_,i) => i);
  const all = 8191, elements = m => V.filter(i => (m >> i) & 1);
  const edges = V.flatMap(i => V.filter(j => i < j && ((rows[i] >> j) & 1)).map(j => [i,j]));
  check(edges.length === 28 && V.every(i => V.every(j => ((rows[i]>>j)&1) === ((rows[j]>>i)&1))), 'original symmetric graph');
  const orbit = [0,1,1,0,2,3,3,1,3,3,1,0,0];
  const cap = orbit.map(k => [[0,4],[4,-4],[4,0],[5,0]][k]);
  const plus = (a,b) => a.map((n,i) => n+b[i]);
  const minus = (a,b) => a.map((n,i) => n-b[i]);
  const product = (a,b) => [a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[1]*b[1]];
  const polynomial = x => edges.reduce((s,[i,j]) => plus(s,product(x[i],x[j])), [0,0,0]);

  // Algebraic numbers are (a+b sqrt(29))/d, with a positive common denominator.
  const rational = (a,d=1) => d<0 ? [-a,0,-d] : [a,0,d];
  const zero=rational(0), tenth=rational(1,10), theta=[-5,1,4];
  function radicalSign(a,b) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(b), 'integer arithmetic');
    const sa=Math.sign(a), sb=Math.sign(b);
    if (!a || !b || sa===sb) return sa||sb;
    const discriminant=BigInt(a)**2n-29n*BigInt(b)**2n;
    return sa*(discriminant<0n?-1:discriminant>0n?1:0);
  }
  function compare(x,y) {
    return radicalSign(x[0]*y[2]-y[0]*x[2], x[1]*y[2]-y[1]*x[2]);
  }
  function evaluate(p,t) {
    const [a,b,c=0]=p, [h,r,d]=t;
    return radicalSign(a*d*d+b*h*d+c*(h*h+29*r*r), b*r*d+2*c*h*r);
  }
  const maximum=(x,y)=>compare(x,y)<0?y:x, minimum=(x,y)=>compare(x,y)>0?y:x;
  const opened=(t,l,r)=>compare(l,t)<0&&compare(t,r)<0;
  const constant=[30,0,0], falling=[34,-40,-16];
  const phases=[
    {name:'zero',l:zero,r:zero,p:constant,s:zero},
    {name:'before',l:zero,r:theta,p:constant,s:rational(1,20)},
    {name:'switch',l:theta,r:theta,p:constant,s:theta},
    {name:'after',l:theta,r:tenth,p:falling,s:rational(49,500)},
    {name:'tenth',l:tenth,r:tenth,p:falling,s:tenth}
  ];
  const mass=[[0,0]], internal=[[0,0,0]], independent=[true];
  for(let mask=1;mask<=all;mask++) {
    const rest=mask&(mask-1), i=31-Math.clz32(mask^rest);
    mass[mask]=plus(mass[rest],cap[i]);
    internal[mask]=plus(internal[rest],product(cap[i],mass[rest&rows[i]]));
    independent[mask]=independent[rest] && !(rest & rows[i]);
  }
  check(mass[all].join()==='40,0', 'normalized line');
  const corner=(full,pivot)=>V.map(i=>i===pivot?minus([20,0],mass[full]):(full>>i)&1?cap[i]:[0,0]);
  function restrict(iv,linear) {
    const [b,m]=linear;
    if(!m) return b>=0;
    const t=rational(-b,m);
    if(m>0) iv[0]=maximum(iv[0],t); else iv[1]=minimum(iv[1],t);
    return compare(iv[0],iv[1])<=0;
  }

  // Classify every zero of a nonnegative quadratic on a closed interval.
  // Strictly internal zeros are exactly the interior double roots.
  function zeros(diff,l,r) {
    const atL=evaluate(diff,l), atR=evaluate(diff,r);
    check(atL>=0 && atR>=0, 'negative feasible endpoint');
    if(diff.every(c=>c===0)) return {identity:true,points:[]};
    const pts=[];
    if(!atL) pts.push(l);
    if(compare(l,r)<0 && !atR) pts.push(r);
    if(diff[2]>0) {
      const v=rational(-diff[1],2*diff[2]);
      if(opened(v,l,r)) {
        const sign=evaluate(diff,v);
        check(sign>=0,'negative interior value');
        if(!sign) pts.push(v);
      }
    }
    return {identity:false,points:pts};
  }
  function atKey(x,t) {
    return x.map(([a,b])=>[a*t[2]+b*t[0],b*t[1]].join('/')).join(',');
  }
  function endpointFamily(phase) {
    const point=compare(phase.l,phase.r)===0, map=new Map();
    let tested=0, feasible=0, winningLabels=0;
    for(const p of V) for(let full=0;full<=all;full++) if(!(full & (1<<p))) {
      tested++;
      const r=minus([20,0],mass[full]), iv=[phase.l,phase.r];
      if(!restrict(iv,r)||!restrict(iv,minus(cap[p],r)))continue;
      const [low,high]=iv, onePoint=compare(low,high)===0;
      if(!point && onePoint && !opened(low,phase.l,phase.r))continue;
      feasible++;
      const x=corner(full,p), z=zeros(minus(polynomial(x),phase.p),low,high);
      let wins=z.identity || z.points.length>0;
      if(!point) {
        check(!z.points.some(t=>opened(t,phase.l,phase.r)),'isolated interior optimal policy');
        if(z.identity) check(compare(low,phase.l)===0 && compare(high,phase.r)===0,
          'optimal policy with only a partial feasibility interval');
        wins=z.identity;
      }
      if(!wins)continue;
      winningLabels++;
      const key=point?atKey(x,phase.s):JSON.stringify(x);
      if(!map.has(key))map.set(key,{x,labels:[]});
      map.get(key).labels.push([full,p]);
    }
    check(tested===53248,'full original policy census');
    return {tested,feasible,winningLabels,points:[...map.values()]};
  }

  function faceAt(x,t) {
    let full=0,free=0;
    for(const i of V) {
      const pos=evaluate(x[i],t), leftover=evaluate(minus(cap[i],x[i]),t);
      check(pos>=0 && leftover>=0,'physical box');
      if(evaluate(cap[i],t)===0)continue;
      if(!leftover)full|=1<<i;else if(pos)free|=1<<i;
    }
    return [full,free];
  }
  const faceKey=f=>f.join(':');
  function relativeInteriors(t,target) {
    const active=V.filter(i=>evaluate(cap[i],t)>0).reduce((m,i)=>m|(1<<i),0);
    const result=new Set();
    let independentInterior=0,stationary=0;
    for(let f=active;;f=(f-1)&active) {
      const r=minus([20,0],mass[f]), rr=evaluate(r,t), rem=active^f;
      if(!rr && !evaluate(minus(internal[f],target),t))result.add(faceKey([f,0]));
      if(rr>0)for(let q=rem;q;q=(q-1)&rem) {
        if(!independent[q] || evaluate(minus(mass[q],r),t)<=0)continue;
        independentInterior++;
        const v=elements(q), d=mass[f&rows[v[0]]];
        if(v.some(i=>evaluate(minus(mass[f&rows[i]],d),t)!==0))continue;
        stationary++;
        const diff=minus(plus(internal[f],product(r,d)),target);
        check(evaluate(diff,t)>=0,'stationary relative interior lowered the claimed optimum');
        if(!evaluate(diff,t)) result.add(faceKey([f,q]));
      }
      if(!f)break;
    }
    return {result,independentInterior,stationary};
  }

  function classify(phase) {
    const family=endpointFamily(phase), ep=family.points, n=ep.length, point=compare(phase.l,phase.r)===0;
    const edges=[], neighbors=ep.map(()=>[]), faces=new Set(), corners=ep.map((e,id)=>{
      const f=faceAt(e.x,phase.s);check(elements(f[1]).length<=1,'endpoint is not extremal');faces.add(faceKey(f));
      return {id,physical_face:f,representative_full_and_pivot:e.labels[0],policy_labels:e.labels.length};
    });
    let midpointPairs=0;
    function noCoincidence(x,y) {
      if(point)return;
      const differences=x.map((a,i)=>minus(a,y[i]));
      const pivot=differences.find(d=>d[0]||d[1]);
      check(pivot,'duplicate functional endpoints');
      if(!pivot[1])return;
      const meet=rational(-pivot[0],pivot[1]);
      check(!opened(meet,phase.l,phase.r)||differences.some(d=>evaluate(d,meet)!==0),'hidden endpoint collision');
    }
    for(let i=0;i<n;i++)for(let j=0;j<i;j++) {
      midpointPairs++;
      const x=ep[i].x,y=ep[j].x;
      noCoincidence(x,y);
      // Twice the midpoint has sum 40. Its energy is four times the midpoint energy.
      const twice=x.map((a,k)=>plus(a,y[k]));
      const d=minus(polynomial(twice),phase.p.map(v=>4*v));
      const z=zeros(d,phase.l,phase.r);
      if(!point)check(!z.points.some(t=>opened(t,phase.l,phase.r)),'isolated midpoint contact');
      if(!(z.identity || point && !evaluate(d,phase.s)))continue;
      let full=0,free=0;
      for(const k of V) {
        if(!evaluate(cap[k],phase.s))continue;
        if(!evaluate(minus(cap[k].map(n=>2*n),twice[k]),phase.s))full|=1<<k;
        else if(evaluate(twice[k],phase.s)>0)free|=1<<k;
      }
      check(elements(free).length===2 && independent[free],'midpoint not on unique physical 1-face');
      const fk=faceKey([full,free]);check(!faces.has(fk),'duplicate physical side');faces.add(fk);
      edges.push({endpoints:[j,i],full,free});neighbors[i].push(j);neighbors[j].push(i);
    }
    for(let i=0;i<n;i++) for(const j of neighbors[i]) for(const k of neighbors[j])
      check(!neighbors[k].includes(i),'three vertices could span a minimizing 2-face');
    const seen=new Set(), components=[];
    for(let i=0;i<n;i++)if(!seen.has(i)) {
      const set=new Set([i]), stack=[i];
      while(stack.length)for(const j of neighbors[stack.pop()])if(!set.has(j)){set.add(j);stack.push(j)}
      const ids=[...set].sort((a,b)=>a-b), deg=ids.map(j=>neighbors[j].length);
      const shape=deg.length===2 && deg.every(n=>n===1)?'closed interval':
        deg.length===4 && deg.every(n=>n===2)?'four-edge circle':'unexpected';
      check(shape!=='unexpected','unexpected component type');
      ids.forEach(j=>seen.add(j));
      components.push({shape,vertices:ids,sides:edges.filter(e=>set.has(e.endpoints[0])).map(e=>[e.full,e.free])});
    }
    const audit=relativeInteriors(phase.s,phase.p);
    check(audit.result.size===faces.size && [...audit.result].every(f=>faces.has(f)),
      'stationary-face and symbolic midpoint censuses disagree');
    return {case:phase.name,witness:phase.s,originalPolicies:family.tested,feasiblePolicyLabels:family.feasible,
      winningPolicyLabels:family.winningLabels,uniqueVertices:n,orderedGraphEdges:28,
      testedEndpointPairs:midpointPairs,closedSides:edges.length,
      stationaryAtWitness:audit.stationary,independentRelativeInteriorsAtWitness:audit.independentInterior,
      components,corners,edges};
  }
  const outcome=phases.map(classify);

  // Verify the compact four-interval/five-circuit formula against every enumerated physical side.
  const segments=[[300,[7,10]],[579,[7,10]],[3392,[1,2]],[4768,[1,2]]];
  const earlyCircuit=[[592,288],[560,320],[336,544],[304,576]];
  const circuits=[
    [3417,[1,2,5,9]], [4793,[1,2,6,8]], [6460,[6,7,9,10]], [6739,[5,7,8,10]]
  ];
  const mask=arr=>arr.reduce((m,i)=>m|(1<<i),0);
  const same=(a,b)=>a.length===b.length && a.every((entry,index)=>entry===b[index]);
  for(const [f,p] of segments){
    check(same(internal[f],[0,0,0]) && same(minus([20,0],mass[f]),[6,0]),'interval residual');
    check(p.every(i=>same(mass[f&rows[i]],[5,0])) && !(rows[p[0]]&(1<<p[1])),'interval cost 30');
  }
  const lateCircuit=[];
  for(const [f,p] of circuits){
    const r=minus([20,0],mass[f]), d=[9,4];
    check(same(r,[2,-8]) && p.every(i=>same(mass[f&rows[i]],d)),'late circuit residual and marginal');
    check(same(plus(internal[f],product(r,d)),falling),'late constant part');
    const local=edges.filter(([i,j])=>p.includes(i)&&p.includes(j));
    check(local.length===2 && new Set(local.flat()).size===4,'late forbidden matching');
    for(const i of p)for(const j of p)if(i<j && !(rows[i]&(1<<j)))lateCircuit.push([f,mask([i,j])]);
  }
  const D=[5,6,8,9], dEdges=edges.filter(([i,j])=>D.includes(i)&&D.includes(j));
  check(dEdges.map(pair=>pair.join()).join(';')==='5,6;8,9' && D.every(i=>!(rows[4]&(1<<i))),
    'fixed early circuit physical energy');
  for(const row of outcome){
    const t=row.witness,active=mask(V.filter(i=>evaluate(cap[i],t)>0));
    const expected=[];
    if(['zero','before','switch'].includes(row.case)){
      for(const [f,p] of segments)expected.push(faceKey([f&active,mask(p)]));
      for(const [f,q] of earlyCircuit)expected.push(faceKey([f&active,q]));
    }
    if(['switch','after','tenth'].includes(row.case))for(const z of lateCircuit)expected.push(faceKey(z));
    const actual=row.edges.map(e=>faceKey([e.full,e.free])).sort();
    check(same(expected.sort(),actual),'compact physical faces differ at '+row.case);
  }
  return {graphRows:rows,coordinateScale:40,halfMass:20,switchParameter:'(sqrt(29)-5)/4',
    beforePolynomial:constant,afterPolynomial:falling,phaseDefinitions:['t=0','0<t<theta','t=theta','theta<t<1/10','t=1/10'],
    cases:outcome};
}

const source=readFileSync(new URL('../../c00-sharpness/C00PrimitiveGuard.lean',import.meta.url),'utf8');
const sha=createHash('sha256').update(source).digest('hex');
if(sha!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('unregistered original graph');
const rowText=source.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows=[...rowText.matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row index');return +m[2]});
console.log(JSON.stringify({sourceSHA256:sha,...classifyPlateau(rows)},null,2));
