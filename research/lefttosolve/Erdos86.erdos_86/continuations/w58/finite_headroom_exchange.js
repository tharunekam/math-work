'use strict';

// node finite_headroom_exchange.js
function check(value,msg){if(!value)throw Error(msg);}
function pop(x){let n=0;while(x){n++;x&=x-1;}return n;}
function cube(n){
  const N=2**n,edges=[],faces=[],id=new Map();
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){
    id.set(n*x+i,edges.length);edges.push([x,i]);
  }
  const lookup=(x,i)=>id.get(n*(x&~(1<<i))+i);
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
    faces.push([lookup(x,i),lookup(x^(1<<j),i),lookup(x,j),lookup(x^(1<<i),j)]);
  }
  return {N,edges,faces,lookup};
}
const switching=[];
for(let n=2;n<=5;n++){
  const {N,edges,faces}=cube(n),even=[],odd=[];
  for(let x=0;x<N;x++)(pop(x)%2?odd:even).push(x);
  const pos=new Map(even.map((x,j)=>[x,j])), signs=new Int8Array(N);
  let total=0,best=0,examples=2**even.length;
  for(let a=0;a<examples;a++){
    for(const x of even)signs[x]=1-2*((a>>pos.get(x))&1);
    let signed=0;
    for(const y of odd){
      let v=0;for(let i=0;i<n;i++)v+=signs[y^(1<<i)]*(1-2*(pop(y&((1<<i)-1))%2));
      signs[y]=v>=0?1:-1;signed+=Math.abs(v);
    }
    total+=signed;best=Math.max(best,signed);
    if(n<=4||a%257===0) {
      const flags=edges.map(([x,i])=>signs[x]*signs[x^(1<<i)]*(1-2*(pop(x&((1<<i)-1))%2)));
      for(const f of faces)check(f.reduce((p,i)=>p*flags[i],1)===-1,'covered signing');
      check(flags.reduce((s,v)=>s+v,0)===signed,'actual signed count');
    }
  }
  const bin=Array.from({length:2**n},(_,x)=>Math.abs(n-2*pop(x))).reduce((s,v)=>s+v,0);
  check(total*2**n===examples*odd.length*bin,'switching expectation');
  check(best**2<=n*odd.length**2,'covered upper bound');
  switching.push({n,evenSignChoices:examples,maxRetained:(edges.length+best)/2});
}
function orbit(n){
  const D=cube(n), maps=[];
  function rot(x,d){
    return ((x<<d)|(x>>(n-d)))&((1<<n)-1);
  }
  for(let d=0;d<n;d++)for(let a=0;a<D.N;a++)if(!(pop(a)%2)){
    maps.push(D.edges.map(([x,i])=>D.lookup(rot(x,d)^a,(i+d)%n)));
  }
  for(let j=0;j<D.edges.length;j++){
    check(new Set(maps.map(m=>m[j])).size===D.edges.length,'sharp transitivity');
  }
  return {D,maps};
}
const orbitChecks=[];
for(let n=2;n<=8;n++){
  const {D,maps}=orbit(n);orbitChecks.push({n,edges:D.edges.length,group:maps.length});
}
function packing() {
  const {D,maps}=orbit(3),E=D.edges.length, q=maps.length;
  const faceCounts=mask=>D.faces.map(f=>f.reduce((s,i)=>s+((mask>>i)&1),0));
  const half=[];
  let target=0,best=0;
  for(let g=0;g<2**E;g++){
    const count=pop(g),fc=faceCounts(g);
    if(count===E/2)half.push(g);
    if(count>best&&fc.every(k=>k>0&&k<4)) {target=g;best=count;}
  }
  const mapMask=(mask,m)=>m.reduce((out,newId,id)=>out|(((mask>>id)&1)<<newId),0);
  const targets=maps.map(m=>mapMask(target,m));
  let tests=0;
  for(const g of half){
    const parents=maps.map(m=>mapMask(g,m)),children=Array(q).fill(0);
    for(let e=0;e<E;e++){
      const sourceCount=parents.reduce((s,h)=>s+((h>>e)&1),0);
      const available=targets.flatMap((h,k)=>(h&(1<<e))?[k]:[]);
      check(sourceCount===E/2&&available.length===best,'physical counts');
      for(let z=0;z<sourceCount;z++)children[available[(z+e+g)%best]]|=1<<e;
      check(children.reduce((s,h)=>s+((h>>e)&1),0)===sourceCount,'source multiplicity');
    }
    for(let k=0;k<q;k++){
      const fc=faceCounts(children[k]);
      check((children[k]&~targets[k])===0&&fc.every(x=>x<4),'actual square-free subgraph');
      const dropped=best-pop(children[k]);
      check(fc.filter(x=>x===0).length<=2*dropped,'vacancy charge');
      tests+=fc.length;
    }
  }
  return {halfGraphs:half.length,copies:q,targetEdges:best,childFaces:tests};
}

function colorMatchingSlots(D,requests,slots) {
  const half=D.N/2,left=[],right=[];
  for(let x=0;x<D.N;x++)(pop(x)%2?right:left).push(x);
  const L=new Map(left.map((x,i)=>[x,i])),R=new Map(right.map((x,i)=>[x,i]));
  const mult=left.map(()=>new Int32Array(half)),real=left.map(()=>new Int32Array(half));
  const index=left.map(()=>new Int32Array(half).fill(-1));
  D.edges.forEach(([x,i],e)=>{
    const y=x^(1<<i),a=L.get(pop(x)%2?y:x),b=R.get(pop(x)%2?x:y);
    mult[a][b]=requests[e];real[a][b]=requests[e];index[a][b]=e;
  });
  const leftDef=left.map((_,a)=>slots-mult[a].reduce((s,k)=>s+k,0));
  const rightDef=right.map((_,b)=>slots-mult.reduce((s,row)=>s+row[b],0));
  check(leftDef.concat(rightDef).every(x=>x>=0),'maximum request degree');
  for(let a=0,b=0;a<half&&b<half;){
    const fill=Math.min(leftDef[a],rightDef[b]);mult[a][b]+=fill;
    leftDef[a]-=fill;rightDef[b]-=fill;if(!leftDef[a])a++;if(!rightDef[b])b++;
  }
  const colors=[];
  for(let slot=0;slot<slots;slot++) {
    const match=new Int32Array(half).fill(-1);
    function augment(a,seen) {
      for(let b=0;b<half;b++)if(mult[a][b]&&!seen[b]){
        seen[b]=1;if(match[b]<0||augment(match[b],seen)){match[b]=a;return true;}
      }
      return false;
    }
    for(let a=0;a<half;a++)check(augment(a,new Uint8Array(half)),'perfect matching');
    const chosen=[];
    for(let b=0;b<half;b++){
      const a=match[b];mult[a][b]--;
      if(real[a][b]>0){chosen.push(index[a][b]);real[a][b]--;}
    }
    colors.push(chosen);
  }
  check(real.every(row=>row.every(v=>v===0)),'all requests colored');return colors;
}
function parityReserve(D,delta,r) {
  const E=D.edges.length,h=r/2,base=D.edges.reduce((s,[x,i],e)=>s|((pop(x&~(1<<i))%2)<<e),0);
  const all=2**E-1,children=Array.from({length:r},(_,k)=>k<h?base:(all^base));
  for(let phase=0;phase<2;phase++)for(const change of [1,-1]){
    const req=delta.map((d,e)=>{
      const bit=((base>>e)&1)^phase;
      return (change===1&&bit===0)||(change===-1&&bit===1)?Math.max(0,change*d):0;
    });
    colorMatchingSlots(D,req,h).forEach((es,k)=>es.forEach(e=>children[phase*h+k]^=1<<e));
  }
  for(let e=0;e<E;e++)check(children.reduce((s,g)=>s+((g>>e)&1),0)===h+delta[e],'parity physical multiplicity');
  for(const g of children){
    check(Math.abs(pop(g)-E/2)<=D.N/2,'one matching net density');
    for(const f of D.faces){const count=f.reduce((s,e)=>s+((g>>e)&1),0);check(count>=1&&count<=3,'exact coverage and square-freeness');}
  }
  return children;
}
function exactPacking(){
  const D2=cube(2);let controls=0;
  for(let v=0;v<625;v++){
    let z=v;const ds=[];for(let e=0;e<4;e++){ds.push(z%5-2);z=Math.floor(z/5);}
    parityReserve(D2,ds,8);controls++;
  }
  const {D,maps}=orbit(3),E=D.edges.length;
  const target=Array.from({length:2**E},(_,g)=>g).find(g=>pop(g)===9&&D.faces.every(f=>{
    const v=f.reduce((s,e)=>s+((g>>e)&1),0);return v===1||v===3;
  }));
  let seed=173433821;
  function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  function load(g,q){
    const bits=maps.map(m=>m.reduce((s,e,k)=>s|(((g>>k)&1)<<e),0));
    const counts=Array(E).fill(0);
    for(let i=0;i<q;i++){const v=bits[random()%bits.length];for(let e=0;e<E;e++)counts[e]+=(v>>e)&1;}
    return counts;
  }
  let ensembles=0,totalChildren=0,totalCases=0,rejected=0;
  for(const edgeCount of [4,5,6,7,8]){
    const g=Array.from({length:2**E},(_,v)=>v).filter(v=>pop(v)===edgeCount);
    for(let a=0;a<12;a++){
      const source=g[random()%g.length],q=360,m=120*Math.abs(edgeCount-6),r=q-m;
      let accepted=false;
      for(let trial=0;trial<500&&!accepted;trial++){
        const c=load(source,q),d=load(edgeCount>=6?target:4095^target,m);
        const delta=c.map((v,e)=>v-d[e]-r/2);
        if(Math.max(...delta.map(Math.abs))*6>r){rejected++;continue;}
        const children=parityReserve(D,delta,r);
        for(let e=0;e<E;e++)check(d[e]+children.reduce((s,v)=>s+((v>>e)&1),0)===c[e],'full ensemble physical count');
        totalCases+=D.faces.length*q;totalChildren+=q;ensembles++;accepted=true;
      }
      check(accepted,'found exact finite original-isometry ensemble');
    }
  }
  return {fourEdgeDiscrepancyVectors:controls,sourceTemplateEnsembles:ensembles,children:totalChildren,
    childSquareCount:totalCases,unselectedSamples:rejected};
}


function balancedFlexibleRows() {
  const {D}=orbit(3),E=D.edges.length,n=3,q=96,h=q/(2*n);
  const base=D.edges.reduce((s,[x,i],e)=>s|((pop(x&~(1<<i))%2)<<e),0),all=2**E-1;
  let state=0x3e9f11bc;
  function randomVertex(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>29;}
  const maps=[];
  for(let d=0;d<n;d++)for(let a=0;a<8;a++)maps.push(D.edges.map(([x,i])=>{
    const rotated=((x<<d)|(x>>(n-d)))&7;return D.lookup(rotated^a,(i+d)%n);
  }));
  let graphs=0,translationsOnly=0,physical=0,childFaces=0,nonuniform=0;
  for(let g=0;g<=all;g++)if(pop(g)===6) {
    const balanced=[0,1,2].every(i=>pop((g>>(4*i))&15)===2);
    const images=maps.map(m=>m.reduce((out,id,e)=>out|(((g>>e)&1)<<id),0));
    let c=null;
    for(let trial=0;trial<200;trial++) {
      const counts=Array(E).fill(0);
      for(let k=0;k<q;k++){
        const mask=images[8*(balanced?0:(k%n))+randomVertex()];
        for(let e=0;e<E;e++)counts[e]+=(mask>>e)&1;
      }
      if(counts.every(v=>Math.abs(v-q/2)<=h)){c=counts;break;}
    }
    check(c!==null,'admissible original samples');
    if(c.some(v=>v!==q/2))nonuniform++;
    const children=Array.from({length:q},(_,k)=>k%(2*h)<h?base:(all^base));
    for(let i=0;i<n;i++){
      let cursor=0;
      for(let e=4*i;e<4*i+4;e++){
        for(let z=0;z<2*h;z++)children[2*h*i+z]&=~(1<<e);
        const demand=c[e]-q/2+h;for(let a=0;a<demand;a++)children[2*h*i+(cursor+a)%(2*h)]|=1<<e;
        cursor=(cursor+demand)%(2*h);
      }
      check(cursor===0,'balanced cyclic table');
    }
    for(let e=0;e<E;e++){
      check(children.reduce((s,mask)=>s+((mask>>e)&1),0)===c[e],'every physical multiplicity');
      physical++;
    }
    for(const mask of children){
      for(let i=0;i<n;i++)check(pop((mask>>(4*i))&15)===2,'exact direction half');
      for(const f of D.faces){
        const count=f.reduce((s,e)=>s+((mask>>e)&1),0);check(count>=1&&count<=3,'all child faces covered');childFaces++;
      }
    }
    graphs++;if(balanced)translationsOnly++;
  }
  return {graphs,translationsOnly,copiesPerGraph:q,physicalCounts:physical,childFaces,nonuniformPhysicalEnsembles:nonuniform};
}

console.log(JSON.stringify({switching,orbitChecks,packing:packing(),matchingReserve:exactPacking(),balancedFlexibleRows:balancedFlexibleRows()},null,2));
