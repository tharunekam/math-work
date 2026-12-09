"use strict";
function replay(){
 const check=(b,m)=>{if(!b)throw Error(m)}, pop=x=>{let s=0;while(x){s+=x&1;x>>=1}return s};
 const out={graphs:0,eligible:0,faces:0,selectors:0,split_comparisons:0,baseline_checks:0,exact_score_set_faces:0,regret_checks:0,literal_optima:0,literal_fixed:0,strict_improvements:0,by_dimension:{},first_strict:null};
 let seed=9120587;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 for(let n=3;n<=5;n++){
  let N=1<<n, all=N-1, X=Array.from({length:N},(_,i)=>i), I=Array.from({length:n},(_,i)=>i),idx=I.map(()=>Array(N)),bits=[],faces=[],parity=0n;
  for(let i of I)for(let x of X)if(!(x>>i&1)){let b=1n<<BigInt(bits.length);idx[i][x]=idx[i][x^(1<<i)]=b;bits.push({i,x,b});if(pop(x)%2)parity|=b}
  for(let i of I)for(let j of I)if(i<j)for(let x of X)if(!(x>>i&1)&&!(x>>j&1))faces.push({i,j,x,b:idx[i][x]|idx[i][x^(1<<j)]|idx[j][x]|idx[j][x^(1<<i)]});
  const valid=g=>faces.every(f=>(g&f.b)!==f.b);
  const stats=g=>[bits.filter(e=>g&e.b).length,faces.filter(f=>!(g&f.b)).length];
  const by=out.by_dimension[n]={graphs:0,eligible:0,strict:0,max_gain_scaled:0};
  function run(g){
   check(valid(g),"input");out.graphs++;by.graphs++;const [e,V]=stats(g),D=2*e-bits.length;if(D<=0||V<=0)return;
   out.eligible++;by.eligible++;const cache=new Map();
   function solve(f,x){
    const key=f*N+x;if(cache.has(key))return cache.get(key);
    let free=all^f,m=pop(free),rows=I.map(i=>bits.filter(b=>b.i===i&&(b.x&f)===x&&!(f>>i&1)&&(g&b.b)).length);
    let vac=faces.filter(a=>!(f>>a.i&1)&&!(f>>a.j&1)&&(a.x&f)===x&&!(g&a.b));
    const score=S=>V*I.reduce((a,i)=>a+((S>>i&1)?2*rows[i]-(1<<(m-1)):0),0)-D*vac.filter(a=>(S>>a.i&1)&&(S>>a.j&1)).length;
    let term=-Infinity,keep=0,values=new Set(),sum=0,count=0;
    for(let S=free;;S=(S-1)&free){let z=score(S);check(Number.isSafeInteger(z),"integer");if(z>term){term=z;keep=S}values.add(z);sum+=z;count++;out.selectors++;if(S===0)break}
    let a4=2*V*I.reduce((a,i)=>a+((free>>i&1)?2*rows[i]-(1<<(m-1)):0),0)-D*vac.length;
    check(4*sum===count*a4&&4*term>=a4,"half selector exact mean");out.baseline_checks++;
    let H=term,choice={keep},splits=[];
    if(m>2)for(let i of I)if(free>>i&1){let bit=1<<i,l=solve(f|bit,x),r=solve(f|bit,x|bit),z=l.H+r.H;
      // The half-retention loss when querying i is exactly the incident score.
      let drift=2*V*(2*rows[i]-(1<<(m-1)))-D*vac.filter(a=>a.i===i||a.j===i).length;
      check(a4-l.a4-r.a4===drift,"query drift");out.split_comparisons++;
      if(z>H){H=z;choice={i,l,r}}splits.push({i,l,r,z});
      if(n<=4)for(let a of l.values)for(let b of r.values)values.add(a+b);
    }
    if(n<=4){check(H===Math.max(...values),"independent attainable score set");out.exact_score_set_faces++}
    check(H>=term&&4*H>=a4&&splits.every(s=>H>=s.z),"Bellman cap");out.faces++;
    let obj={f,x,free,m,term,keep,a4,H,choice,splits,values};cache.set(key,obj);return obj
   }
   let root=solve(0,0);check(root.a4===D*V,"root baseline");
   function leaf(F,x,optimal){if(!optimal||F.choice.i===undefined)return optimal?F.choice.keep:F.keep;let c=F.choice;return leaf(x>>c.i&1?c.r:c.l,x,true)}
   for(let optimal of [false,true]){
    let h=0n;for(let b of bits){let S=leaf(root,b.x,optimal);if((S>>b.i&1)?!!(g&b.b):!!(parity&b.b))h|=b.b}
    let [ee,vv]=stats(h);check(valid(h)&&V*(2*ee-bits.length)-D*vv===(optimal?root.H:root.term),"literal output optimum");
    if(optimal)out.literal_optima++;else out.literal_fixed++;
    if(optimal&&root.H>root.term&&!out.first_strict)out.first_strict={n,input:"0x"+g.toString(16),input_edges:e,input_empty:V,fixed_score:root.term,adaptive_score:root.H,output:"0x"+h.toString(16),output_edges:ee,output_empty:vv};
   }
   function regret(F){if(!F.splits.length||rnd(3)===0)return [F.term,F.H-F.term];let s=F.splits[rnd(F.splits.length)],l=regret(s.l),r=regret(s.r);let actual=l[0]+r[0],loss=F.H-s.z+l[1]+r[1];check(loss>=0&&F.H-actual===loss,"telescoping regret");out.regret_checks++;return[actual,loss]}
   for(let k=0;k<5;k++)regret(root);
   if(root.H>root.term){out.strict_improvements++;by.strict++;by.max_gain_scaled=Math.max(by.max_gain_scaled,root.H-root.term)}
  }
  if(n===3){for(let g=0n;g<(1n<<BigInt(bits.length));g++)if(valid(g))run(g)}
  else {for(let t=0;t<180;t++){let a=bits.slice();for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let g=0n;for(let b of a)if(valid(g|b.b))g|=b.b;run(g);if(t%3===0){let kept=bits.filter(b=>g&b.b);run(g^kept[rnd(kept.length)].b)}}if(n===5)run(0xb6df79ef7a97e95cbff4n)}
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
