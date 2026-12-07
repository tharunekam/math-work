"use strict";
// Native exact replay. All site coordinates and sums use BigInt.
function check(t, label) { if (!t) throw Error(label); }
function b3(a) {
  const sums = new Set();
  for (let i = 0; i < a.length; i++) for (let j = i; j < a.length; j++)
    for (let k = j; k < a.length; k++) {
      const u = a[i] + a[j] + a[k];
      if (sums.has(u)) return false;
      sums.add(u);
    }
  return true;
}
const abs = x => x < 0n ? -x : x;
function gaps(a) {
  const d = new Set();
  for(let i=0;i<a.length;i++) for(let j=0;j<i;j++) d.add(abs(a[i]-a[j]));
  return d;
}
function audit(B,groups,cross) {
  const D=gaps(B), n=groups.reduce((s,g)=>s+g.length,0);
  const graph=[], owner=[];
  for(let c=0;c<groups.length;c++) for(const x of groups[c]) {graph.push(x);owner.push(c);}
  const adj=graph.map(x=>graph.map(y=>x!==y&&D.has(abs(x-y))));
  let edges=0,min=n;
  for(let i=0;i<n;i++){
    const d=adj[i].filter(Boolean).length; min=Math.min(min,d); edges+=d;
    for(let c=0;c<groups.length;c++){
      const t=adj[i].filter((e,j)=>e&&owner[j]===c).length;
      check(t===(owner[i]===c?groups[c].length-1:2),"per-clique degree");
    }
  }
  for(let i=0;i<groups.length;i++) for(let j=i+1;j<groups.length;j++){
    const seen=new Set();
    for(let v=0;v<n;v++) if(owner[v]===i&&!seen.has(v)){
      let stack=[v],k=0;seen.add(v);
      while(stack.length) {
        const u=stack.pop();k++;
        for(let w=0;w<n;w++) if(adj[u][w]&&(owner[w]===i||owner[w]===j)&&owner[u]!==owner[w]&&!seen.has(w)){
          seen.add(w);stack.push(w);
        }
      }
      check(k===cross,"cross-component length");
    }
  }
  return {n,edges:edges/2,min,cross};
}
function packages(r,k) {
  const offs=Array.from({length:r},(_,i)=>BigInt(i*i+1));
  const B=[],g=offs.map(()=>[]);
  for(let z=0;z<k;z++) {
    const c=32n**BigInt(k*r+z+1);
    for(let i=0;i<r;i++){
      const e=32n**BigInt(z*r+i);
      const a=(c+e)*1000n,b=(c-e)*1000n-offs[i];
      B.push(a,b);g[i].push(a+offs[i],b+offs[i]);
    }
  }
  if(k<=8) {check(b3(B),"B3 host");check(b3(g.flat()),"B3 sample");}
  return audit(B,g,4);
}
function opposite(k){
  const B=[],g=[];
  let T=100n;
  for(let i=0;i<k;i++){
    const w=[T,20n*T,400n*T]; const hi=w[0]+w[1]+w[2]+1n;
    B.push(...w,hi);g.push(...w);T=100n*hi;
  }
  check(b3(B),"opposite host");check(!b3([...g,...g.map(x=>-1n-x)]),"opposite sample");
  return audit(B,[g,g.map(x=>-1n-x)],6);
}
function triangleFreeChecks(){
  const X=Array.from({length:6},(_,i)=>10n**BigInt(i)), pairs=[];
  for(let i=0;i<6;i++)for(let j=0;j<i;j++)pairs.push([i,j]);
  let count=0;
  for(let m=0;m<2**pairs.length;m++){
    const adj=X.map(()=>X.map(()=>false)); const D=[];
    for(let i=0;i<pairs.length;i++) if(m&(1<<i)) {
      const [x,y]=pairs[i];adj[x][y]=adj[y][x]=true;D.push(X[x]-X[y]);
    }
    let triangle=false;for(let i=0;i<6;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)
      if(adj[i][j]&&adj[j][k]&&adj[k][i])triangle=true;
    const E=new Set(D),schur=D.some(x=>D.some(y=>E.has(x+y)));
    check(triangle===schur,"Schur/triangle");if(triangle)continue;
    count++;
    const B=[];let c=10000000n;for(const d of D){B.push(c,c+d);c*=10n;}
    check(b3(B),"triangle-free host");const G=gaps(B);
    for(const [x,y] of pairs)check(G.has(X[x]-X[y])===adj[x][y],"exact edge set");
  }
  return count;
}
console.log(JSON.stringify({same:packages(2,6),opposite:opposite(4),three:packages(3,5),large:packages(3,51),triangleFreeLabelledSix:triangleFreeChecks()}));
