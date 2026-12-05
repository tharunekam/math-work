// Only the resulting nonnegative integer certificates are used to establish infeasibility.
const cutPrimes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61];
const intervalLength = 132;

function simplex(rows, rhs, objective) {
  // Every right-hand side is nonnegative, so the original slack basis is feasible.
  const m = rows.length, n = objective.length;
  const D = rows.map((row,i) => Float64Array.from([...row,rhs[i]]));
  D.push(Float64Array.from([...objective.map(c => -c),0]));
  const basic = Array.from({length:m},(_,i) => n+i);
  const nonbasic = Array.from({length:n},(_,i) => i);
  const eps = 1e-9;
  for (let iter = 0; iter < 3000; iter++) {
    let col=-1;
    for (let j=0;j<n;j++) {
      if (D[m][j] >= -eps) continue;
      if (col < 0 || D[m][j] < D[m][col]-eps ||
          (Math.abs(D[m][j]-D[m][col]) <= eps && nonbasic[j] < nonbasic[col])) col=j;
    }
    if (col < 0) {
      const solution=Array(n).fill(0);
      for (let i=0;i<m;i++) if (basic[i]<n) solution[basic[i]]=D[i][n];
      return {value:D[m][n],solution,iterations:iter};
    }
    let pivot=-1,ratio=Infinity;
    for (let i=0;i<m;i++) if (D[i][col]>eps) {
      const next=D[i][n]/D[i][col];
      if (next < ratio-eps || (Math.abs(next-ratio)<=eps && (pivot<0 || basic[i]<basic[pivot]))) {
        pivot=i;ratio=next;
      }
    }
    if (pivot<0) throw Error("unbounded profile LP");
    const row=D[pivot], inv=1/row[col];
    for (let i=0;i<=m;i++) if (i!==pivot && Math.abs(D[i][col])>1e-14) {
      const a=D[i][col]*inv;
      for (let j=0;j<=n;j++) if (j!==col) D[i][j]-=row[j]*a;
      D[i][col]=-a;
    }
    for (let j=0;j<=n;j++) if(j!==col) row[j]*=inv;
    row[col]=inv;
    [basic[pivot],nonbasic[col]]=[nonbasic[col],basic[pivot]];
  }
  return null;
}
function profileData(fixed) {
  const sites=Array.from({length:intervalLength},(_,i) => i+1)
    .filter(n => fixed.every(([p,r]) => n%p!==r));
  const free=cutPrimes.filter(p=>fixed.every(([q])=>q!==p));
  const buckets=free.map(p => {
    const groups=Array.from({length:p},()=>[]);
    sites.forEach((n,i)=>groups[n%p].push(i));
    return groups.filter(group=>group.length);
  });
  return {sites,free,buckets};
}
function exactWeights(data, weights) {
  const total=weights.reduce((a,b)=>a+b,0);
  let cap=0;
  for (const groups of data.buckets) {
    let max=0;
    for (const group of groups) {
      let sum=0;for (const i of group) sum+=weights[i];
      max=Math.max(max,sum);
    }
    cap+=max;
  }
  if (cap>=total) return null;
  if (!weights.every(w=>Number.isSafeInteger(w)&&w>=0) || !Number.isSafeInteger(total)) throw Error("unsafe integer");
  return {type:"weights",sites:data.sites.map((n,i)=>[n,weights[i]]).filter(([,w])=>w>0)};
}
function weightedLeaf(fixed) {
  const data=profileData(fixed), S=data.sites.length,P=data.free.length;
  const unit=exactWeights(data,Array(S).fill(1));
  if (unit) return unit;
  const rows=[],rhs=[],objective=[...Array(S).fill(1),...Array(P).fill(-1)];
  rows.push([...Array(S).fill(1),...Array(P).fill(0)]);rhs.push(1);
  for(let i=0;i<P;i++) for(const members of data.buckets[i]) {
    const row=Array(S+P).fill(0);
    row[S+i]=-1;for(const ix of members)row[ix]=1;
    rows.push(row);rhs.push(0);
  }
  const lp=simplex(rows,rhs,objective);
  if(!lp||lp.value<1e-8) return null;
  const w=lp.solution.slice(0,S);
  for(let scale=1;scale<=4096;scale=scale<192?scale+1:scale*2){
    const cert=exactWeights(data,w.map(v=>Math.max(0,Math.round(scale*v))));
    if(cert)return cert;
  }
  return exactWeights(data,w.map(v=>Math.max(0,Math.round(1e6*v))));
}
function makeTree(fixed, stats) {
  stats.nodes++;
  const leaf=weightedLeaf(fixed);
  if(leaf) {
    stats.leaves++;
    stats.maxDepth=Math.max(stats.maxDepth,fixed.length-3);
    return leaf;
  }
  const {free}=profileData(fixed);
  if (!free.length)throw Error("unexcluded assignment: "+JSON.stringify(fixed));
  const p=free[0];
  return {prime:p,children:Array.from({length:p},(_,r)=>makeTree([...fixed,[p,r]],stats))};
}

const profiles=[];
for(let j=0;j<3;j++)for(let k=0;k<5;k++) {
  const stats={nodes:0,leaves:0,maxDepth:0};
  const tree=makeTree([[2,0],[3,j],[5,k]],stats);
  profiles.push({profile:[0,j,k],tree});
}
console.log(JSON.stringify({length:132,profiles}));
