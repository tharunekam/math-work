import fs from 'node:fs';
import {createHash} from 'node:crypto';
const requireTrue = (v, m) => { if (!v) throw Error(m); };
const labels = [0,1,2,3,4,5,6];
const input = fs.readFileSync(process.argv[2]);
const bundle = fs.readFileSync(process.argv[3]);
const rows = input.toString().trim().split('\n').map(l => l.split(' ').map(Number));
const pack = JSON.parse(bundle);
const hash = b => createHash('sha256').update(b).digest('hex');
requireTrue(hash(input) === 'c2d10761e32902fdf56756967d89a28598ed33f49969e120e197195af951ed40', 'seven-colour parent file');
const triples = [];
for (let k=2;k<7;k++) for(let j=1;j<k;j++) for(let i=0;i<j;i++) triples.push([i,j,k]);
const ordinal = Object.fromEntries(triples.map((q,i)=>[q.join(),i]));
const directions = labels.flatMap(i=>labels.filter(j=>j!==i).map(j=>[i,j]));
function tensor(raw,out) {
  const g = BigInt(raw);
  return (i,j,k) => {
    if (i===j) return i===k ? 0 : out[i]>>k&1;
    if (j===k) return out[j]>>i&1;
    if (i===k) return out[i]>>j&1;
    return Number((g>>BigInt(ordinal[[i,j,k].sort((a,b)=>a-b).join()]))&1n);
  };
}
function orientations(raw,arcs) {
  const A=tensor(raw,Array(7).fill(0));
  const compat=directions.map(([i,j],u) => directions.reduce((mask,[k,l],v) => {
    return u===v || i===l && j===k || i===k && A(i,j,l) ? mask : mask|(1n<<BigInt(v));
  },0n));
  const out=[],selected=[];
  function go(candidates) {
    if(selected.length===arcs){
      const dirs=Array(7).fill(0);
      for(const v of selected){const [i,j]=directions[v];dirs[i]|=1<<j;}
      out.push(dirs.join());return;
    }
    const vertices=[],colors=[];let remaining=candidates,color=0;
    while(remaining){
      color++;let batch=remaining;
      while(batch){
        const bit=batch&-batch,v=bit.toString(2).length-1;
        vertices.push(v);colors.push(color);remaining^=bit;batch&=~bit;batch&=~compat[v];
      }
    }
    for(let z=vertices.length-1;z>=0;z--){
      if(selected.length+colors[z]<arcs)return;
      const v=vertices[z];selected.push(v);go(candidates&compat[v]);selected.pop();
      candidates^=1n<<BigInt(v);
    }
  }
  go((1n<<42n)-1n);
  return out;
}
const pending=new Set();
for(const [raw,e,a] of rows)if(2*e+a===62)
  for(const d of orientations(raw,a)){
    const key=raw+'/'+d;requireTrue(!pending.has(key),'duplicate computed orientation');pending.add(key);
  }
const weights={T:0,R:0,H:0};
for(const item of pack.roster){
  requireTrue(pending.delete(item.ordinary+'/'+item.out.join()),'unexpected roster member');
  const A=tensor(item.ordinary,item.out), [tag,...args]=item.proof, base=item.lower;
  const ordered=base.reduce((s,i)=>s+base.reduce((t,j)=>t+base.reduce((t,k)=>t+A(i,j,k),0),0),0);
  requireTrue(ordered===15 && new Set(base).size===3,'lower bound');
  weights[tag]++;
  if(tag==='T'){
    const [a,b]=args;
    requireTrue(a!==b&&labels.every(i=>labels.every(j=>A(a,i,j)===A(b,i,j))),'non-twin pair');
  }else if(tag==='R'){
    const [a,b,p]=args,B=[a,b,p],order=[a,b,...labels.filter(i=>!B.includes(i))];
    requireTrue(new Set(B).size===3,'invalid anchor');
    for(const i of labels)requireTrue(B.reduce((s,j)=>s+B.reduce((t,k)=>t+A(i,j,k),0),0)===5,'linear term');
    const H=(i,j)=>BigInt(B.reduce((s,k)=>s+A(i,j,k),0));
    let M=order.map(i=>order.map(j=>H(i,j)-H(i,p)-H(p,j)+H(p,p)));
    for(let step=0;step<2;step++){
      const d=M[0][0];requireTrue(d<0n,'invalid negative pivot');
      M=M.slice(1).map(row=>row.slice(1).map((v,j)=>-d*v+row[0]*M[0][j+1]));
    }
    requireTrue(M.every(row=>row.every(v=>v===0n)),'nonzero Schur complement');
  }else{
    requireTrue(tag==='H','unknown reduction');
    const [t,p]=args,repl=pack.targets[t],B=tensor(repl.ordinary,repl.out);
    requireTrue([...p].sort().join()===labels.join(),'non-bijective relabelling');
    requireTrue(labels.every(i=>labels.every(j=>labels.every(k=>A(i,j,k)===B(p[i],p[j],p[k])))),'tensor mismatch');
  }
}
requireTrue(pending.size===0,'missing uniform winner');
function permutations(a) {return a.length?a.flatMap(x=>permutations(a.filter(y=>x!==y)).map(l=>[x,...l])):[[]];}
const alcoves=permutations([1,2,3,4,5,6]).filter(r=>r.filter((x,i)=>i>0&&r[i-1]>x).length===2).map(r=>{
  const path=[0,...r,0];
  return labels.map(h=>labels.map(i=>{const a=path[i],b=path[i+1];return BigInt(a<b?(a<=h&&h<b):(a<=h||h<b));}));
});
requireTrue(alcoves.length===302,'rank permutations');
const nodes={C:0,M:0,L:0,S:0},sum=a=>a.reduce((v,x)=>v+x,0n);
function gcd(a,b) {return b?gcd(b,a%b):a;}
for(const target of pack.targets){
  const p=tensor(target.ordinary,target.out),A=(i,j,k)=>BigInt(p(i,j,k));
  const pairs=labels.flatMap(i=>labels.filter(j=>j>i).map(j=>[i,j]));
  const curv=pairs.map(([a,b])=>labels.map(i=>A(i,a,a)+A(i,b,b)-2n*A(i,a,b)
    +(BigInt(i===b)-BigInt(i===a))*(A(a,b,b)-A(a,a,b))));
  const memo=new Map();
  function moments(v,w){
    const x=v.join(),y=w.join(),key=x<y?x+'|'+y:y+'|'+x;
    if(memo.has(key))return memo.get(key);
    const m=labels.map(i=>5n*sum(v)*sum(w)-9n*sum(labels.map(j=>v[j]*sum(labels.map(k=>w[k]*A(i,j,k))))));
    memo.set(key,m);return m;
  }
  function visit(t,gen){
    const tag=t[0];nodes[tag]++;
    if(tag==='S'){
      const [,p,q,l,h]=t;requireTrue(0<=p&&p<q&&q<7,'bad subdivision');
      const add=gen[p].map((e,k)=>e+gen[q][k]),d=add.reduce(gcd),r=add.map(e=>e/d);
      const left=[...gen],right=[...gen];left[p]=right[q]=r;visit(l,left);visit(h,right);return;
    }
    if(tag==='M'||tag==='L'){
      const used=new Set();let total=0n;
      for(const [i,w] of t[1]){
        requireTrue(Number.isInteger(i)&&0<=i&&i<(tag==='M'?7:21)&&!used.has(i),'multiplier index');used.add(i);
        requireTrue(Number.isSafeInteger(w)&&w!==0&&(tag==='M'||w>0),'invalid multiplier');total+=BigInt(w);
      }requireTrue(total>0n,'multiplier total');
    }
    if(tag==='L'){
      for(const v of gen)requireTrue(sum(t[1].map(([i,w])=>BigInt(w)*sum(v.map((x,j)=>x*curv[i][j]))))>=0n,'invalid chord');
      return;
    }
    requireTrue(tag==='C'||tag==='M','unrecognized certificate');
    for(let i=0;i<7;i++)for(let j=i;j<7;j++){
      const m=moments(gen[i],gen[j]);
      if(tag==='M')requireTrue(sum(t[1].map(([h,w])=>BigInt(w)*m[h]))>=0n,'invalid stationary mixture');
      else for(let k=j;k<7;k++)requireTrue(sum(gen[k].map((x,h)=>x*m[h]))>=0n,'invalid cubic');
    }
  }
  requireTrue(target.cells.length===302,'incomplete cell list');
  target.cells.forEach((v,i)=>visit(v,alcoves[i]));
}
console.log(JSON.stringify({uniform_representative_assignments:pack.roster.length,routes:weights,
  seven_colour_cone_representatives:pack.targets.length,alcoves:pack.targets.length*alcoves.length,nodes,
  lower_value:'5/9',upper_value:'5/9',rows_sha256:hash(input),certificate_sha256:hash(bundle)}));
