function main(){
  let result={schema:1,dimensions:[],endpoint_checks:0,geometric_face_checks:0,order_checks:0,conflict_faces:0,hybrid_checks:0,hybrid_face_checks:0,perturbation_checks:0,block_checks:0};
  function check(a,msg){if(!a)throw Error(msg)}
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  function permutations(a){if(a.length===0)return [[]];return a.flatMap((x,i)=>permutations(a.filter((_,j)=>j!==i)).map(t=>[x,...t]))}
  let seed=0x43554245;function random(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k}
  for(const n of [4,6,8,10,12]){
    let N=1<<n,K=N/2,E=n*K,m=n/2,axes=Array.from({length:n},(_,i)=>i),full=(1<<m)-1;
    function graph(mask){let rows=Array.from({length:n},()=>new Uint8Array(N));for(let i=0;i<n;i++){let p=i>>1,other=3<<(2*p);for(let x=0;x<N;x++){let phase=parity(x&~other)^((mask>>p)&1);rows[i][x]=+(phase===(i&1))}}return rows}
    function faces(rows,cover){let count=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let bi=1<<i,bj=1<<j;for(let x=0;x<N;x++)if(!(x&(bi|bj))){let s=rows[i][x]+rows[i][x^bj]+rows[j][x]+rows[j][x^bi];check(s<4&&(!cover||s>0),"face");count++}}return count}
    function countRows(rows){for(let i=0;i<n;i++){let s=0;for(let x=0;x<N;x++){check(rows[i][x]===rows[i][x^(1<<i)],"edge invariant");if(!(x&(1<<i)))s+=rows[i][x]}check(s===K/2,"row count")}result.endpoint_checks++;result.geometric_face_checks+=faces(rows,true)}
    let A=graph(0);countRows(A);
    let masks=n<=6?Array.from({length:1<<m},(_,i)=>i):[0,1,full,full>>1];
    let ords=n===4?permutations(axes):[axes,axes.slice().reverse(),axes.filter(i=>i%2===0).concat(axes.filter(i=>i%2===1))];
    if(n!==4)for(let a=0;a<8;a++){let o=axes.slice();for(let i=n-1;i>0;i--){let j=random(i+1);[o[i],o[j]]=[o[j],o[i]]}ords.push(o)}
    let cases=0;
    for(let mask of masks){
      let B=graph(mask);countRows(B);let q=0;for(let p=0;p<m;p++)q+=(mask>>p)&1;
      // Literal conflict census for each ordered pair.
      let C=Array.from({length:n},()=>Array.from({length:n},()=>[]));
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){let bi=1<<i,bj=1<<j;for(let x=0;x<N;x++)if(!(x&(bi|bj))&&B[i][x]&&B[i][x^bj]&&A[j][x]&&A[j][x^bi])C[i][j].push(x);
        check(C[i][j].length===((i>>1)===(j>>1)&&((mask>>(i>>1))&1)?N/8:0),"ordered conflict count")}
      for(let oi=0;oi<ords.length;oi++){
        let order=ords[oi],pos=new Array(n);order.forEach((i,t)=>pos[i]=t);
        let conflicts=[],oldEdges=new Set(),newEdges=new Set(),cuts=Array.from({length:n},()=>new Set());
        for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(pos[i]<pos[j])for(let x of C[i][j]){
          let old=[j*N+x,j*N+(x^(1<<i))],fresh=[i*N+x,i*N+(x^(1<<j))];
          for(let a of old){check(!oldEdges.has(a),"old conflict matching");oldEdges.add(a)}
          for(let a of fresh){check(!newEdges.has(a),"new conflict packing");newEdges.add(a)}
          cuts[j].add(x);conflicts.push({i,j,x,old,fresh});
        }
        check(conflicts.length===q*N/8,"order invariant");check(cuts.reduce((s,a)=>s+a.size,0)===conflicts.length,"cover upper bound");result.order_checks++;result.conflict_faces+=conflicts.length;cases++;
        // Perturb endpoints by arbitrary sampled physical deletions. A surviving
        // conflict packing remains a row matching; check exact loss charge.
        for(let a=0;a<4;a++){
          let goneA=new Set(),goneB=new Set();
          for(let k=0;k<Math.min(80,N);k++){let i=random(n),x=random(N)&~(1<<i);if(A[i][x])goneA.add(i*N+x);i=random(n);x=random(N)&~(1<<i);if(B[i][x])goneB.add(i*N+x)}
          let alive=conflicts.filter(c=>c.old.every(e=>!goneA.has(e))&&c.fresh.every(e=>!goneB.has(e))).length;
          check(alive>=conflicts.length-goneA.size-goneB.size,"robust packing");result.perturbation_checks++;
        }
        // A block order pays only for pairs split across blocks.
        for(let width of [1,2,3,n]){
          let block=pos.map(t=>Math.floor(t/width)),split=0;
          for(let p=0;p<m;p++)if((mask>>p)&1&&block[2*p]!==block[2*p+1])split++;
          let cc=conflicts.filter(c=>block[c.i]<block[c.j]).length;check(cc===split*N/8,"block cost");result.block_checks++;
        }
        if(oi===0 || (n<=6 && oi<3)){
          let current=A.map(row=>row.slice());
          for(let j=0;j<n;j++)for(let x of cuts[j]){current[j][x]=0;current[j][x^(1<<j)]=0}
          result.hybrid_face_checks+=faces(current,false);result.hybrid_checks++;
          for(let i of order){current[i]=B[i].slice();result.hybrid_face_checks+=faces(current,false);result.hybrid_checks++}
          for(let i=0;i<n;i++)for(let x=0;x<N;x++)check(current[i][x]===B[i][x],"endpoint")
        }
      }
    }
    result.dimensions.push({n,E,pairs:m,full_switch_cost:E/8,full_switch_conflict_fraction_denominator:2*(n-1),mask_count:masks.length,orders:ords.length,cases});
  }
  return result;
}
console.log(JSON.stringify(main()));
