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
console.log(JSON.stringify({switching,orbitChecks,packing:packing()},null,2));
