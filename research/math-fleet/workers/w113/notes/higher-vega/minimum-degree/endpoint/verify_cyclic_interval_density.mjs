// Physical mass-interval replay and exact one-atom transport bounds.
import assert from 'node:assert/strict';
const sum=a=>a.reduce((s,v)=>s+v,0);
let seed=219113,hosts=0,arcs=0,profiles=0,transports=0;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);}
function adj(k,x,y){const h=Math.abs(x-y),d=Math.min(h,6*k-h);return k<=d&&d<2*k;}
function generate(k) {
  return Array.from({length:k},()=>{
    const c=Array(6).fill(0);
    if(rand(3)) {
      for(let i=0;i<3;i++)c[i]=c[i+3]=12*(1+rand(9));
    }else c[rand(6)]=12*(1+rand(12));
    return c;
  });
}
function test(cols){
  const k=cols.length,atoms=[],sites=[],edges=[];
  for(let j=0;j<3;j++)for(let r=0;r<k;r++){
    const at={w:0,idx:[]};
    for(const a of [j,j+3])if(cols[r][a]){at.idx.push(sites.length);at.w+=cols[r][a];sites.push({x:a*k+r,w:cols[r][a]});}
    if(at.w)atoms.push(at);
  }
  const N=sum(sites.map(s=>s.w));let E=0;
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)if(adj(k,sites[i].x,sites[j].x)){
    E+=sites[i].w*sites[j].w;edges.push([i,j]);
  }
  const mu=Math.max(0,...cols.filter(c=>c.every(x=>x>0)).map(sum));
  let p=0;for(const a of atoms){a.p=p;p+=a.w;}
  for(const target of [N/3,N/2,2*N/3]) {
    const cuts=new Set(atoms.flatMap(a=>[a.p,(a.p-target+N)%N]));
    let best=Infinity;
    for(const cut of cuts){
      const pick=Array(sites.length).fill(0);
      for(const a of atoms){
        const used=[0,N].reduce((s,t)=>s+Math.max(0,Math.min(a.p+a.w+t,cut+target)-Math.max(a.p+t,cut)),0);
        for(const id of a.idx) pick[id]=used/a.idx.length;
      }
      assert.equal(sum(pick),target);const cost=edges.reduce((s,[i,j])=>s+pick[i]*pick[j],0);best=Math.min(cost,best);arcs++;
    }
    const meanTerm=BigInt(Math.max(0,(target-N/2)*N+E)), n=BigInt(N), m=BigInt(mu);
    assert(16n*BigInt(best)*n*n<=8n*meanTerm*meanTerm+m*m*n*n);profiles++;
  }
  hosts++;
}
for(let j=0;j<450;j++)test(generate(1+rand(10)));
const pos=z=>Math.max(0,z)**2;
function area2(a,b,c,d){return pos(d-a)-pos(d-b)-pos(c-a)+pos(c-b);}
for(let q=0;q<=8;q++)for(let side=0;side<2;side++)for(let j=0;j<70;j++){
  const intervals=Array.from({length:2},()=>{const a=rand(9);return [a,a+rand(9-a)];});
  const [l,r]=intervals,[m,n]=[1+rand(7),1+rand(7)];const A=side?8-q:0,B=A+q;
  const old=m*area2(...l,A,B)+n*area2(A,B,...r);
  const all=m*area2(...l,0,8)+n*area2(0,8,...r);
  // mass units 1/8; the left is 2*8 times the unscaled change of triangular areas
  assert(q*all-8*old<=8*Math.max(m,n)*q*(8-q));
  transports++;
}
console.log(JSON.stringify({hosts,arcs,profiles,transports}));
