"use strict";

function model(axis, data, p, width, statistics) {
  const L = axis[0].length;
  const N = axis.slice(1).reduce((n,x) => n*x.length,1);
  const volume = L*N;
  const mod = x => (x%p+p)%p;
  const inverse = x => {
    for (let j=1; j<p; j++) if (mod(j*x)===1) return j;
    throw Error("Anchors must be distinct modulo p");
  };
  const coeffPair = (s,t,left,right) => {
    const scale = inverse(t-s);
    const slopes = left.map((v,i) => mod((right[i]-v)*scale));
    const intercepts = left.map((v,i) => mod(v-s*slopes[i]));
    return [intercepts,slopes];
  };
  if (data.size===0) throw Error("Empty input");
  if (axis.length===1) {
    const keys = Array.from(data.keys());
    const first = keys[0], second = keys[1];
    const [base,slope] = second===undefined
      ? [data.get(first),Array(width).fill(0)]
      : coeffPair(axis[0][first],axis[0][second],data.get(first),data.get(second));
    for (const [x,values] of data) for (let k=0;k<width;k++) {
      if (mod(base[k]+axis[0][x]*slope[k])!==values[k]) throw Error("Input line is not affine");
    }
    statistics.lines++;
    return [base,slope];
  }
  const rows = Array.from({length:L},() => new Map());
  const counts = Array(N).fill(0);
  for (const [i,v] of data) {
    const x = Math.floor(i/N), u = i%N;
    rows[x].set(u,v);
    counts[u]++;
  }
  if (data.size<4*N) {
    statistics.thin++;
    const best = rows.reduce((a,b) => a.size>=b.size ? a : b);
    const lower = model(axis.slice(1),best,p,width,statistics);
    const zeros = lower.map(v => v.map(() => 0));
    return lower.concat(zeros);
  }
  statistics.thick++;
  let best = [], s = -1, t = -1;
  for (let a=0;a<L;a++) for (let b=a+1;b<L;b++) {
    const common = [];
    for (const u of rows[a].keys()) {
      if (2*counts[u]*N>=data.size && rows[b].has(u)) common.push(u);
    }
    if (common.length>best.length) { best=common; s=a; t=b; }
  }
  if (8n*BigInt(best.length)*BigInt(volume)**2n<BigInt(data.size)**2n*BigInt(N)) {
    throw Error("Distinct-anchor lower bound failed");
  }
  const vector = new Map(best.map(u => [u,rows[s].get(u).concat(rows[t].get(u))]));
  const lower = model(axis.slice(1),vector,p,2*width,statistics);
  const coeff = lower.map(v => coeffPair(axis[0][s],axis[0][t],v.slice(0,width),v.slice(width)));
  return coeff.map(v=>v[0]).concat(coeff.map(v=>v[1]));
}

function evaluate(axis,coeff,i,p) {
  const coord = [];
  for (let j=axis.length-1;j>=0;j--) {
    coord[j]=axis[j][i%axis[j].length];
    i=Math.floor(i/axis[j].length);
  }
  const value = coeff[0].map(()=>0);
  for (let mask=0;mask<coeff.length;mask++) {
    let monomial=1;
    for (let j=0;j<axis.length;j++) {
      if (mask & (1<<(axis.length-j-1))) monomial=monomial*coord[j]%p;
    }
    for (let t=0;t<value.length;t++) value[t]=(value[t]+monomial*coeff[mask][t])%p;
  }
  return value;
}

function verifyCase(axis,data,p,statistics) {
  const coeff=model(axis,data,p,1,statistics);
  const volume=axis.reduce((n,x)=>n*x.length,1);
  let agree=0;
  for (const [i,v] of data) if (evaluate(axis,coeff,i,p)[0]===v[0]) agree++;
  const power=(1<<axis.length)-1;
  const denominator=[0,1,16,16384][axis.length];
  if (BigInt(agree)*BigInt(denominator)*BigInt(volume)**BigInt(power-1)<BigInt(data.size)**BigInt(power)) {
    throw Error("Final polynomial missed its claimed agreement");
  }
  return {volume,inputs:data.size,agreement:agree};
}

function affineLine(values,p) {
  const entries=values.map((v,i)=>[v,i]).filter(([v])=>v!==null);
  if (entries.length<=2) return true;
  const [[a,x],[b,y]]=entries;
  return entries.every(([c,z])=>((c-a)*(y-x)-(z-x)*(b-a))%p===0);
}

function run() {
  const statistics={lines:0,thin:0,thick:0};
  const axis=[[0,1,2],[0,1,2]], tallies={maps:0,partial:0,strictlyPartialFit:0};
  for (let code=1;code<4**9;code++) {
    let tmp=code;
    const vals=[];
    for(let i=0;i<9;i++){const v=tmp%4;vals.push(v?v-1:null);tmp=Math.floor(tmp/4)}
    const rows=[0,1,2].map(k=>vals.slice(3*k,3*k+3));
    const cols=[0,1,2].map(k=>[vals[k],vals[k+3],vals[k+6]]);
    if (![...rows,...cols].every(v=>affineLine(v,3))) continue;
    const data=new Map(vals.flatMap((v,i)=>v===null?[]:[[i,[v]]]));
    const r=verifyCase(axis,data,3,statistics);tallies.maps++;
    if (data.size<9) tallies.partial++;
    if (r.agreement<data.size) tallies.strictlyPartialFit++;
  }
  const cubes=[];
  for (const p of [5,7,11,13,17]) for (const mode of [0,1,2,3]) {
    const a=Array.from({length:p},(_,i)=>(3*i+1)%p), cube=[a,a,a];
    const data=new Map();
    for(let i=0;i<p;i++)for(let j=0;j<p;j++)for(let k=0;k<p;k++) {
      const x=a[i],y=a[j],z=a[k], tagged=x*2<p;
      if(mode===1 && (tagged!==(y*2<p))) continue;
      if(mode===2 && ((x+2*y+3*z)%5===0)) continue;
      if(mode===3 && (tagged!==(y*2<p)|| (y*2<p)!==(z*2<p))) continue;
      const offset=(mode===1||mode===3)&&tagged?5*x*y*z+2*z+1:0;
      const v=(x*y*z+4*x*z+2*y*z+3*z+x+offset)%p;
      data.set(i*p*p+j*p+k,[v]);
    }
    cubes.push({p,mode,...verifyCase(cube,data,p,statistics)});
  }
  return {field3_plane:tallies,cubes,steps:statistics};
}

if (require.main === module) process.stdout.write(JSON.stringify(run(),null,2)+"\n");
