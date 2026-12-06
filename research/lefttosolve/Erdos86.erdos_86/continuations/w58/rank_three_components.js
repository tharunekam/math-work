'use strict';
const assert = require('node:assert/strict');
function parity(x) {
  let y=x, b=0;
  while(y){b^=1;y&=y-1;}
  return b;
}
function pop(x) {
  let y=x>>>0, n=0;
  while(y){n++;y=(y&(y-1))>>>0;}
  return n;
}
function expand(xs){
  let a=[0];for(const v of xs)a=a.concat(a.map(z=>z^v));return a.sort((u,v)=>u-v);
}
function spaces(n,i,r){
  const chars=Array.from({length:(1<<n)-1},(_,k)=>k+1).filter(c=>!(c>>i&1));
  const seen=new Map();
  function walk(b,k){
    if(b.length===r){
      const all=expand(b),set=all.reduce((a,x)=>(a|(1<<x))>>>0,0);
      if(!seen.has(set))seen.set(set,{b:[...b],all,set});
      return;
    }
    const flat=expand(b);
    for(let j=k;j<chars.length;j++)if(!flat.includes(chars[j]))walk([...b,chars[j]],j+1);
  }
  walk([],0);return [...seen.values()];
}
function rows(n,i){
  const N=1<<n,mask=n===5?0xffffffff:0xffff, result=[];
  for(const v of spaces(n,i,3)){
    const index=Array.from({length:N},(_,x)=>v.b.reduce((s,h,a)=>s+(parity(x&h)<<a),0));
    for(let point=0;point<8;point++)for(let l=1;l<8;l++){
      const low=v.b.reduce((x,q,a)=>x^((l>>a&1)?q:0),0);
      let E=0,F=0;
      for(let x=0;x<N;x++){
        if(index[x]===point)E|=1<<x;
        if(index[x]===point||parity((index[x]^point)&l))F|=1<<x;
      }
      E>>>=0;F>>>=0;
      const flags=Array.from({length:n},(_,j)=>{
        let shifted=0,ep=0;
        for(let x=0;x<N;x++){
          if(F>>>(x^(1<<j))&1)shifted|=1<<x;
          if(E>>>(x^(1<<j))&1)ep|=1<<x;
        }
        return {O:(F&shifted)>>>0,Z:(~(F|shifted)&mask)>>>0,
                line:(E|ep)>>>0,arc:!(low>>j&1)};
      });
      result.push({E,F,V:v.set,low,flags});
    }
  }
  return result;
}
function joins(a,b,i,j){
  const u=a.flags[j],v=b.flags[i];
  return !((u.O&v.O)||(u.Z&v.O)||(v.Z&u.O));
}
function scan(n){
  const R=[0,1,2].map(i=>rows(n,i));const counts={rows:R[0].length,pairs:0,valid:0,squareFreePairs:0,defectCounts:{},arcs:0,nonarcs:0,legalTriples:0,tripleArcs:0};
  const ok01=R[0].map(()=>[]),ok12=R[1].map(()=>[]),ok02=R[0].map(()=>new Uint8Array(R[2].length));
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
    for(let u=0;u<R[i].length;u++)for(let v=0;v<R[j].length;v++){
      const a=R[i][u],b=R[j][v];
      counts.pairs++;
      const p=a.flags[j],q=b.flags[i];
      if(!(p.O&q.O)){
        counts.squareFreePairs++;
        const roots=pop((p.Z&q.O)|(q.Z&p.O)), units=8*roots/(1<<n);
        assert.ok([0,1,2,4].includes(units));
        counts.defectCounts[units]=(counts.defectCounts[units]||0)+1;
      }
      if(!joins(a,b,i,j))continue;counts.valid++;
      if(i===0&&j===1)ok01[u].push(v);
      if(i===0&&j===2)ok02[u][v]=1;
      if(i===1&&j===2)ok12[u].push(v);
      const f=a.flags[j],g=b.flags[i];
      assert.ok(!(f.arc&&g.arc));const arc=f.arc||g.arc;
      assert.equal(!!(a.E&b.E),arc);
      if(!arc){counts.nonarcs++;continue;}
      counts.arcs++;
      assert.equal(f.line,g.line);
      assert.equal(pop(a.V&b.V),4);
      assert.equal(pop(a.E&b.E),1<<(n-4));
    }
  }
  for(let u=0;u<R[0].length;u++)for(const v of ok01[u])for(const w of ok12[v]){
    if(!ok02[u][w])continue;counts.legalTriples++;
    const list=[R[0][u],R[1][v],R[2][w]];
    for(let i=0;i<3;i++){
      const j=(i+1)%3,k=(i+2)%3,a=list[i],b=list[j],z=list[k];
      if(!(a.E&b.E))continue;counts.tripleArcs++;
      assert.ok(((a.V&b.V)&~z.V)!==0);
      if(a.E&z.E){
        const dir0=a.V&b.V, dir1=a.V&z.V;assert.notEqual(dir0,dir1);
        const bOutside=b.V&~a.V,zOutside=z.V&~a.V;
        let plusA=0;
        for(let x=0;x<1<<n;x++)if(bOutside>>>x&1){
          for(let y=0;y<1<<n;y++)if(a.V>>>y&1)plusA|=1<<(x^y);
          break;
        }
        assert.ok(!(zOutside&~plusA));
      }
    }
  }
  return counts;
}

function paddedNine(){
  const table=[0xcd,0xa7,0xf4,0x9e,0xd3,0xb9,0xea,0x7f];
  function edge(x,i){
    const y=x&255;
    if(i===8)return parity(y);
    const e=y^(parity(y)<<i);let v=0;
    for(let k=0;k<8;k++)if((e>>k)&1)v^=k;
    return (table[v]>>(v^i))&1;
  }
  const counts=Array(9).fill(0),faces=Array(5).fill(0);
  for(let x=0;x<512;x++)for(let i=0;i<9;i++)if(!(x>>i&1)){
    counts[i]+=edge(x,i);assert.equal(edge(x,i),edge(x^(1<<i),i));
    for(let j=i+1;j<9;j++)if(!(x>>j&1)){
      faces[edge(x,i)+edge(x^(1<<j),i)+edge(x,j)+edge(x^(1<<i),j)]++;
    }
  }
  const edges=counts.reduce((s,a)=>s+a,0);
  assert.equal(edges,1472);assert.equal(faces[4],0);
  assert.equal(faces.reduce((s,v)=>s+v,0),4608);
  return {counts,faces,edges};
}
function twoQuarterCheck(){
  const n=4,N=1<<n,mask=(1<<N)-1,small=rows(n,2);
  function quarters(i){
    const result=[];
    for(const v of spaces(n,i,2))for(let o=0;o<4;o++){
      let F=0;
      for(let x=0;x<N;x++){
        const q=v.b.reduce((s,b,a)=>s+(parity(b&x)<<a),0);
        if(q!==o)F|=1<<x;
      }
      const flags=Array.from({length:n},(_,j)=>{
        let sh=0;
        for(let x=0;x<N;x++)if((F>>(x^(1<<j)))&1)sh|=1<<x;
        const chars=v.all.filter(c=>c&&!(c>>j&1));
        return {O:F&sh,Z:~(F|sh)&mask,character:chars.length===1?chars[0]:0};
      });
      result.push({V:v.set,F,flags});
    }
    return result;
  }
  const a=quarters(0),b=quarters(1);let checks=0;
  for(const u of a)for(const v of b)if(joins(u,v,0,1))for(const w of small){
    if(!joins(u,w,0,2)||!joins(v,w,1,2))continue;
    const h=u.flags[1].character;
    assert.equal(h,v.flags[0].character);assert.ok(h>>2&1);
    assert.ok((u.flags[2].character>>1&1)&&(v.flags[2].character&1));
    assert.ok((w.V>>u.flags[2].character&1)&&(w.V>>v.flags[2].character&1));
    checks++;
  }
  assert.ok(checks>0);return checks;
}

function componentCosts(){
  let masks=0,min4=Infinity,rankLabels=0,least=Infinity;
  for(let code=0;code<729;code++){
    const indeg=[0,0,0,0],out=[0,0,0,0]; let a=code;
    for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
      const v=a%3;a=Math.floor(a/3);
      if(v===1){out[i]++;indeg[j]++;}if(v===2){out[j]++;indeg[i]++;}
    }
    if(indeg.some(x=>!(x&1)))continue;
    const cost=out.reduce((s,d)=>s+(3-d)**2,0);assert.ok(cost>=12);masks++;min4=Math.min(min4,cost);
  }
  for(let b=1;b<=15;b++)for(let c=b+1;c<=15;c++){
    const all=Array.from({length:15},(_,j)=>(3-(1-parity((j+1)&b))-(1-parity((j+1)&c)))**2);
    for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){
      const cost=all.reduce((s,z)=>s+z,0)-all[i]-all[j];assert.ok(cost>=53);least=Math.min(least,cost);rankLabels++;
    }
  }
  return {oddIndegreeOrientations:masks,minimumFourCost:min4,rankLabels,minimumThirteenCost:least};
}
const reports=[scan(4),scan(5)];
const branches={};
function partition(total,budget,ones,high) {
  if(total<0||budget<0)return;
  const k=ones.join(',');
  if(total===0){high.add(k);return;}
  for(let a=ones.length?ones[ones.length-1]:1;a<=4;a++)partition(total-a,budget-a*a,[...ones,a],high);
}
for(let s=11;s<=16;s++){
  const high=new Set();partition(s,16,[],high);branches[s]=[...high].map(t=>t.split(',').map(Number));
}
const mixed13=branches[13].filter(t=>t.length<=12);assert.equal(mixed13.length,1);assert.equal(mixed13[0].filter(k=>k===2).length,1);
const mixed14=branches[14].filter(t=>t.length<=13);assert.equal(mixed14.length,1);assert.equal(mixed14[0].filter(k=>k===2).length,1);
console.log(JSON.stringify({dimensions:[4,5],reports,budgetProfiles:branches,quarterTriples:twoQuarterCheck(),nineCube:paddedNine(),componentCosts:componentCosts()},null,2));
