function runAffineSearch() {
  const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let c=a%b;a=b;b=c}return a};
  const prim=v=>{let g=v.reduce(gcd,0); if(!g)return null;v=v.map(x=>x/g);if(v.find(x=>x!==0)<0)v=v.map(x=>-x);return v};
  const key=v=>v.join(",");
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  const feature=([x,y])=>[x*x,2*x*y,y*y];
  const positive=([a,b,c])=>a>0&&a*c>b*b;
  const det=([a,b,c])=>a*c-b*b;
  const square=q=>Number.isInteger(Math.sqrt(det(q)));
  function build(W) {
    const D=[];for(let x=0;x<W;x++)for(let y=-(W-1);y<W;y++)if(x>0||y>0)D.push([x,y]);
    const F=D.map(feature), planes=new Map(), forms=new Map();
    function add(q){q=prim(q);if(q&&positive(q))forms.set(key(q),q)}
    add([1,0,1]);
    for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++){
      let h=prim(F[i].map((x,k)=>x-F[j][k]));if(!h)throw Error("duplicate feature");planes.set(key(h),h);
      const [x,y]=D[i],[u,v]=D[j];if(x*v-y*u!==0)add([y*y+v*v,-x*y-u*v,x*x+u*u]);
    }
    const H=[...planes.values()];
    for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++)add(cross(H[i],H[j]));
    const Q=[...forms.values()].map(q=>{let vals=F.map(f=>dot(q,f));return {q,vals,square:square(q)}});
    return {D,F,Q,H,idx:new Map(D.map((d,i)=>[key(d),i]))};
  }
  const diff=(A,B,idx)=>[...new Set(A.flatMap(([x,y])=>B.map(([u,v])=>{let a=u-x,b=v-y;if(a<0||a===0&&b<0){a=-a;b=-b}if(!a&&!b)throw Error("overlap");return idx.get(key([a,b]))})))].sort((a,b)=>a-b);
  const combos=(N,k,cb)=>{let a=[];function go(i){if(a.length===k){cb(a);return}for(let j=i;j<=N-(k-a.length);j++){a.push(j);go(j+1);a.pop()}}go(0)};
  const primeBlocks=[[5,13,17],[29,37,41]];
  function realize(q){
    let [a,b,c]=q,d=Math.sqrt(det(q));if(!Number.isInteger(d))return null;
    for(let x=0;x*x<=a;x++){let y=Math.sqrt(a-x*x);if(!Number.isInteger(y))continue;
      let z=(b*x-d*y)/a,w=(b*y+d*x)/a;if(Number.isInteger(z)&&Number.isInteger(w)&&z*z+w*w===c)return [[x,z],[y,w]];
    }return null;
  }
  let seed=661;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  const results=[];
  for(const W of [3,4,5]){
    const {D,Q,H,idx}=build(W),grid=Array.from({length:W*W},(_,i)=>[i%W,Math.floor(i/W)]);
    const cases=new Map();let masks=0;
    function insert(A,B){masks++;let I=diff(A,B,idx),k=A.length+":"+key(I);if(!cases.has(k))cases.set(k,{I,A,B,count:0});cases.get(k).count++}
    if(W===3){for(let hole=0;hole<9;hole++){let p=grid.filter((_,i)=>i!==hole);combos(7,3,J=>{let S=new Set([0,...J.map(j=>j+1)]);insert(p.filter((_,i)=>S.has(i)),p.filter((_,i)=>!S.has(i)))})}}
    if(W===4){combos(15,7,J=>{let S=new Set([0,...J.map(j=>j+1)]);insert(grid.filter((_,i)=>S.has(i)),grid.filter((_,i)=>!S.has(i)))})}
    if(W===5){for(let n of [8,10,12])for(let s=0;s<48;s++){let p=grid.slice();for(let i=p.length-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]]}insert(p.slice(0,n),p.slice(n,2*n))}
      for(let h=0;h<25;h++){let p=grid.filter((_,i)=>i!==h),A=p.filter(([x,y])=>(x+y)%2===0),B=p.filter(([x,y])=>(x+y)%2===1);if(A.length===B.length)insert(A,B)}
    }
    const summary={W,difference_classes:D.length,hyperplanes:H.length,forms:Q.length,square_det_forms:Q.filter(q=>q.square).length,masks,distinct_masks:cases.size,scope:W<5?"exhaustive unordered balanced masks":"deterministic samples and parity masks",by_n:{},block_cover_count:0,primitive_block_cover_count:0,cover_example:null};
    for(let o of cases.values()){
      const {I,A,B,count}=o,n=A.length;
      const vals=q=>new Set(I.map(i=>q.vals[i]));
      const base=new Set(I.map(i=>D[i][0]**2+D[i][1]**2)).size;
      let best=Infinity,bestSq=Infinity,win=null,winSq=null;
      for(let q of Q){
        const S=vals(q),K=S.size;
        if(K<best){best=K;win=q}
        if(q.square&&K<bestSq){bestSq=K;winSq=q}
        if(q.square&&[...S].every(v=>primeBlocks.every(block=>block.some(p=>v%p===0)))){
          summary.block_cover_count+=count;
          if([...S].reduce(gcd,0)===1){let M=realize(q.q);if(M){summary.primitive_block_cover_count+=count;if(!summary.cover_example||K<summary.cover_example.K)summary.cover_example={A,B,q:q.q,M,K,palette:[...S].sort((a,b)=>a-b)}}}
        }
      }
      let r=summary.by_n[n]??={masks:0,better:0,better_square:0,identity_min:Infinity,all_min:Infinity,square_min:Infinity,best_witness:null,square_witness:null};
      r.masks+=count;if(best<base)r.better+=count;if(bestSq<base)r.better_square+=count;
      r.identity_min=Math.min(r.identity_min,base);
      if(best<r.all_min){r.all_min=best;r.best_witness={A,B,gram:win.q,palette:[...vals(win)].sort((a,b)=>a-b),identity:base}}
      if(bestSq<r.square_min){r.square_min=bestSq;r.square_witness={A,B,gram:winSq.q,M:realize(winSq.q),palette:[...vals(winSq)].sort((a,b)=>a-b),identity:base}}
    }
    results.push(summary);
  }
  return results;
}
console.log(JSON.stringify(runAffineSearch(),null,2));
