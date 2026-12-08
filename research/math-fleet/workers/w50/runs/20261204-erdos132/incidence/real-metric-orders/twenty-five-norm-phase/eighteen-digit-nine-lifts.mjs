import {build,search} from './seventeen-digit-lifts.mjs';

// Normalize a side of the three-hue bank to have squared length one.
function nineLifts(mode,size) {
  const table=build(mode), options=[[]], broad={palettes:0,nodes:0}, feasible=[];
  for(let a=1;a<5;a++) for(let b=a+1;b<5;b++) options[0].push([1,1+5*a,1+5*b]);
  for(let h=2;h<=4;h++){
    const opts=[];
    for(let a=0;a<5;a++) for(let b=a+1;b<5;b++) opts.push([h+5*a,h+5*b]);
    options.push(opts);
  }
  for(const a of options[0]) for(const b of options[1])
    for(const c of options[2]) for(const d of options[3]) {
      const palette=[...a,...b,...c,...d];broad.palettes++;
      const points=search(table,mode,palette,'any',broad,size);
      if(points){
        if(points.length!==size)throw Error('bad witness size');
        for(let i=0;i<points.length;i++)for(let j=0;j<i;j++)
          if(!palette.includes(table[points[i]][points[j]]))throw Error('bad witnessed edge');
        feasible.push({palette,points});
      }
    }
  const refined={palettes:0,nodes:0,survivors:0},checked=new Set();
  for(const {palette} of feasible) {
    if(mode==='tangent') {
      refined.palettes++;
      if(search(table,mode,palette,'nonaffine',refined,size))refined.survivors++;
      continue;
    }
    const bank=[1,2,3,4].map(h=>palette.filter(x=>x%5===h));
    for(const a of [1,3,5,7])for(const b of [1,2,3])
      for(const c of [1,2,3])for(const d of [1,2,3]){
        const masks=[a,b,c,d],slots=bank.map((b,i)=>b.filter((x,j)=>masks[i]&(1<<j)));
        const actual=slots.flat(),base=slots.slice(1).flatMap(s=>s.length===2?s:[]);
        const t=slots[0],choices=t.length===2?t.map(x=>[x]):[t.length===3?t:[]];
        for(const first of choices) {
          const unique=[...first,...base],key=actual.join(',')+';'+unique.join(',');
          if(checked.has(key))continue;checked.add(key);refined.palettes++;
          if(search(table,mode,actual,'noTriangle',refined,size,new Set(unique)))refined.survivors++;
        }
      }
  }
  if(broad.palettes!==6000||feasible.length!==(mode==='ring'?(size===18?26:27):24)||refined.survivors)
    throw Error('unexpected lift census');
  return {mode,broad,feasible,refined};
}
function slopes() {
  const result=[];
  for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u||v) {
    const vals=Array.from({length:5},()=>new Set());
    for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(x||y)
      vals[(x*x+2*y*y)%5].add((2*x*y*u+4*y*y*v)%5);
    if(vals.slice(2).some(s=>s.size>2))continue;
    const counts=vals.slice(1).map(s=>s.size);
    if(counts.some(n=>n!==2))throw Error('unsplit norm bank');
    result.push({u,v,counts});
  }
  return result;
}
function connectivity(size) {
  const V=Array.from({length:25},(_,i)=>i),full=(1<<25)-1,bit=x=>1<<x;
  const add=(a,b)=>((a%5+b%5)%5)+5*(((a/5|0)+(b/5|0))%5);
  const neg=a=>(5-a%5)%5+5*((5-(a/5|0))%5);
  const norm=a=>((a%5)**2+2*(a/5|0)**2)%5;
  const dirs=[5,6,9].map(a=>{
    const t=add(a,a),line=new Set([0,a,t,neg(a),neg(t)]);
    if(![2,3].includes(norm(a)))throw Error('wrong direction');
    const graph=V.map(x=>V.reduce((m,y)=>{
      const z=add(y,neg(x));return !line.has(z)&&norm(z)!==1?m|bit(y):m;
    },0));
    return {graph,forward:V.map(x=>bit(add(x,a))),twice:V.map(x=>bit(add(x,t)))};
  });
  function connected(mask,g) {
    if(!mask)return false;
    let seen=mask&-mask,last=0;
    while(last!==seen){last=seen;for(let x=last;x;x&=x-1)seen|=mask&g[31-Math.clz32(x&-x)];}
    return mask===seen;
  }
  const stats={supports:0,firstGoodDirection:[0,0,0],failures:0};
  function examine(U) {
    const S=full^U;stats.supports++;
    for(const [i,{graph,forward,twice}] of dirs.entries()) {
      let A=0,B=0;
      for(let x=S;x;x&=x-1){
        const v=x&-x,j=31-Math.clz32(v);
        if(S&forward[j])A|=v;
        if(S&twice[j])B|=v;
      }
      if(connected(A,graph)&&connected(B,graph)){stats.firstGoodDirection[i]++;return;}
    }
    stats.failures++;
  }
  function complements(k,next,U) {
    if(k===25-size){examine(U);return;}
    for(let i=next;i<=size+k;i++)complements(k+1,i+1,U|bit(i));
  }
  complements(1,1,1);
  if(stats.supports!==(size===18?134596:346104)||stats.failures)throw Error('no usable direction');
  return stats;
}
const size=Number(process.argv[2] || 18);
if(size!==17 && size!==18)throw Error('size must be 17 or 18');
console.log(JSON.stringify({lifts:['ring','tangent'].map(mode=>nineLifts(mode,size)),slopes:slopes(),directions:connectivity(size)},null,2));
