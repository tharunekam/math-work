'use strict';
function binom(n,k){if(n<k)return 0;let b=1;for(let i=1;i<=k;i++)b=b*(n-k+i)/i;return b;}
function audit(A,h,ordinary=true){
  function sums(S,k){
    let out=new Set([0]);
    for(let i=0;i<k;i++){let next=new Set();for(const u of out)for(const v of S)next.add(u+v);out=next;}
    return out;
  }
  if(ordinary !== (sums(A,h).size===binom(A.length+h-1,h)))throw Error('incorrect row class');
  let edges=[];
  for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(i!==j)edges.push([i,A[j]-A[i]]);
  if(new Set(edges.map(e=>e[1])).size!==edges.length)throw Error('expected unique signed differences');
  let checked=0;const deg=Array(A.length).fill(0), S=[];
  function check(j){
    if(j<edges.length){check(j+1);const [a,gap]=edges[j];deg[a]++;S.push(gap);
      check(j+1);S.pop();deg[a]--;return;}
    const k=h-2,F=sums(S,k+1);
    const lhs=deg.reduce((z,d)=>z+(d?d*binom(d+k-2,k):0),0);
    if(lhs>(k+1)*F.size)throw Error('offset-palette allocation');
    checked++;
  }
  check(0);return {order:h,ordinary,row:A,allRepresentedOffsetSubsets:checked};
}
function verify(){return {command:'node verify_arbitrary_offset_palettes.js',cases:[
  audit([0,1,4,13],3),audit([0,1,6,36],4),audit([0,1,6,36],5),audit([0,1,3],3,false)]};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
