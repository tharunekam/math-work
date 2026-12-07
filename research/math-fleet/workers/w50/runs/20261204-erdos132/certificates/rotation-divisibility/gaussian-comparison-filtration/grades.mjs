// Exhaust every unoriented edge partition of labeled K_n. A row color encodes an
// assignment, centered at site 0; all edge labels see a single bit difference.
function grade(n) {
  const e=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)e.push([i,j]);
  const bits=Array.from({length:2**(n-1)},(_,c)=>e.map(([i,j])=>((((c<<1)>>i)^((c<<1)>>j))&1)));
  const hist=Array(n).fill(0),collide=Array(n).fill(0);
  const v=Array(e.length).fill(0);
  let tested=0;
  function test(k) {
    ++tested;
    const base=[];
    const good=bits.map((row,c)=>{
      const lab=Array(k).fill(-1);
      if(row.some((b,t)=>{const z=lab[v[t]];lab[v[t]]=b;return z>=0&&z!==b;}))return 0;
      let b=c;for(const x of base)b=Math.min(b,b^x);if(b)base.push(b);
      return 1;
    });
    const dim=base.length;
    if(2**dim!==good.reduce((a,b)=>a+b,0))throw Error("dimension");
    const marks=e.map((_,i)=>base.reduce((a,c,s)=>a+(bits[c][i]<<s),0));
    const rows=[],w=[];
    for(const x of marks){let t=x;for(const u of rows)t=Math.min(t,t^u);
      if(t){rows.push(t);w.push(x);}}
    if(rows.length!==dim)throw Error("evaluation not spanning");
    const coord=new Map([[0,0]]);for(const [s,b] of w.entries()){
      for(const [t,value] of [...coord])coord.set(t^b,value+(1<<s));
    }
    const grade=marks.map(x=>x ? 31-Math.clz32(coord.get(x)) : -1);
    const outcomes=Array(k).fill(null);for(let i=0;i<e.length;i++){
      if(outcomes[v[i]]!==null&&outcomes[v[i]]!==grade[i])throw Error("split a label");
      outcomes[v[i]]=grade[i];}
    const hasCollision=marks.includes(0);
    if(new Set(grade).size!==dim+Number(hasCollision))throw Error("lost a grade");
    ++hist[dim];if(hasCollision)++collide[dim];
  }
  function rec(t,k){if(t===v.length){test(k);return;}
    for(let x=0;x<=k;x++){v[t]=x;rec(t+1,Math.max(k,x+1));}}
  rec(0,0);return {n,partitions:tested,byDimension:hist,collisionByDimension:collide};
}
const out={scope:"Every unoriented edge-label partition on two through five labeled sites. Checks only the universal binary comparison algebra; the planar edge extremal bound is a separate theorem.",cases:[2,3,4,5].map(grade)};
console.log(JSON.stringify(out,null,2));