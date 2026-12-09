const report = (function replay(){
 const ck=(a,m)=>{if(!a)throw Error(m)}, pc=x=>{let n=0;while(x){x=(x&(x-1))>>>0;n++}return n},par=x=>pc(x)&1;
 let seed=0x50817839;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 function cube(n){
  const N=1<<n,E=n*N/2,stars=Array(N).fill(0),edges=[],id=Array.from({length:n},()=>Array(N)),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){let y=x^(1<<i),e=edges.length,bit=(1<<e)>>>0;edges.push([x,y]);id[i][x]=id[i][y]=bit;stars[x]=(stars[x]|bit)>>>0;stars[y]=(stars[y]|bit)>>>0}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j))))faces.push({i,j,x,mask:(id[i][x]|id[j][x]|id[i][x^(1<<j)]|id[j][x^(1<<i)])>>>0});
  function canonical(g){let lab=Array(N).fill(0);for(let x=1;x<N;x++){let i=31-Math.clz32(x&-x);lab[x]=lab[x^(1<<i)]^Number(!!(g&id[i][x]))}for(let x=1;x<N;x++)if(lab[x])g=(g^stars[x])>>>0;return g}
  function labels(side){let vs=Array.from({length:N},(_,i)=>i).filter(x=>x&&par(x)===side),out=[0];for(const x of vs)out=out.concat(out.map(g=>(g^stars[x])>>>0));return out}
  function greedy(){let g=0,es=edges.map((_,i)=>(1<<i)>>>0);for(let i=es.length-1;i>0;i--){let j=rand()%(i+1);[es[i],es[j]]=[es[j],es[i]]}for(const bit of es){let z=(g|bit)>>>0;if(!faces.some(f=>((z&f.mask)>>>0)===f.mask))g=z}return g}
  return {n,N,E,faces,edges,id,canonical,labels,greedy}
 }
 const out={orbits:{},all_switches:0,feasible_switches:0,price_identity_checks:0,canonical_checks:0,stationary:{},ratio_stationary:{eligible:0,both_stationary:0,joint_strict:0},padding:{orbit_pairs:0,price_equalities:0,decompositions:0,feasible:0},first_joint_strict:null,first_ratio_joint_strict:null,terminal:{},first_ratio_terminal:null};
 const prices=[0,1,2,4],q2=cube(2),q3=cube(3),q4=cube(4);
 function inspect(q,g,collect=true){
  const R=q.labels(0),C=q.labels(1),F=q.faces.length,W=F+1,even=q.faces.filter(f=>!(pc(g&f.mask)&1)),weights=q.edges.map((_,i)=>even.reduce((s,f)=>s+Number(!!(f.mask&(1<<i))),0));
  const ee=new Int16Array(R.length*C.length).fill(-1),vv=new Int16Array(ee.length).fill(-1),row=Array.from(R,()=>new Int16Array(W).fill(-1)),col=Array.from(C,()=>new Int16Array(W).fill(-1)),glob=new Int16Array(W).fill(-1);
  for(let i=0;i<R.length;i++)for(let j=0;j<C.length;j++){
   const z=(g^R[i]^C[j])>>>0;let empty=0,full=0,weighted=0;
   for(const f of q.faces){let a=(z&f.mask)>>>0;if(!a)empty++;if(a===f.mask)full++}
   for(let k=0;k<q.E;k++)if(z&(1<<k))weighted+=weights[k];
   ck(2*(empty-full)===2*even.length-weighted,"even-face linearization");out.price_identity_checks++;out.all_switches++;
   if(full)continue;let e=pc(z),k=i*C.length+j;ee[k]=e;vv[k]=empty;out.feasible_switches++;
   if(e>row[i][empty])row[i][empty]=e;if(e>col[j][empty])col[j][empty]=e;if(e>glob[empty])glob[empty]=e;
   if((k&1023)===0){ck(q.canonical(z)===g,"orbit canonicalization");out.canonical_checks++}
  }
  function best(a,b,tab){let val=-1e9;for(let v=0;v<tab.length;v++)if(tab[v]>=0)val=Math.max(val,a*tab[v]-b*v);return val}
  const opt=prices.map(b=>best(1,b,glob));
  if(collect){
   const rb=prices.map(b=>row.map(t=>best(1,b,t))),cb=prices.map(b=>col.map((t,j)=>Math.max(best(1,b,t),best(1,b,col[j^(C.length-1)]))));
   // At each price and score, one-side neutral moves connect the incident row and
   // complementary-column pair nodes. Any endpoint with larger maximum permits
   // immediate strict ascent; all other components are closed neutral plateaux.
   for(let z=0;z<prices.length;z++){
    const b=prices[z],key=`Q${q.n}_b${b}`,t=out.terminal[key]??={components:0,suboptimal_components:0,suboptimal_graphs:0,ratio_graphs:0};
    const groups=new Map;
    for(let i=0;i<R.length;i++)for(let j=0;j<C.length;j++){let k=i*C.length+j;if(ee[k]<0)continue;let score=ee[k]-b*vv[k];if(!groups.has(score))groups.set(score,[]);groups.get(score).push(k)}
    for(const [score,ks] of groups){
     let root=Array.from({length:R.length+C.length},(_,i)=>i);function find(i){while(root[i]!==i){root[i]=root[root[i]];i=root[i]}return i}
     function ends(k){let i=Math.floor(k/C.length),j=k%C.length;return [i,R.length+Math.min(j,j^(C.length-1))]}
     for(const k of ks){let [i,j]=ends(k);root[find(i)]=find(j)}
     const comps=new Map;
     for(const k of ks){let i=Math.floor(k/C.length),j=k%C.length,r=find(i);if(!comps.has(r))comps.set(r,{bad:false,ks:[]});const c=comps.get(r);c.ks.push(k);c.bad||=rb[z][i]>score||cb[z][j]>score}
     for(const c of comps.values())if(!c.bad){t.components++;if(score<opt[z]){t.suboptimal_components++;t.suboptimal_graphs+=c.ks.length;for(const k of c.ks)if(vv[k]>0&&ee[k]>q.E/2&&ee[k]-q.E/2===b*vv[k]){t.ratio_graphs++;if(!out.first_ratio_terminal){let w=ee.findIndex((E,k)=>E>=0&&E-b*vv[k]===opt[z]);out.first_ratio_terminal={n:q.n,b,graph:"0x"+((g^R[Math.floor(k/C.length)]^C[k%C.length])>>>0).toString(16),e:ee[k],v:vv[k],component:c.ks.length,score,optimum:opt[z],witness:"0x"+((g^R[Math.floor(w/C.length)]^C[w%C.length])>>>0).toString(16)}}}}}
    }
   }
   for(let i=0;i<R.length;i++)for(let j=0;j<C.length;j++){
    let k=i*C.length+j,e=ee[k],v=vv[k];if(e<0)continue;
    for(let z=0;z<prices.length;z++){let b=prices[z],sc=e-b*v,key=`Q${q.n}_b${b}`,s=out.stationary[key]??={both:0,joint_strict:0};
     if(sc===rb[z][i]&&sc===cb[z][j]){s.both++;if(sc<opt[z]){s.joint_strict++;if(!out.first_joint_strict){let w=ee.findIndex((E,k)=>E>=0&&E-b*vv[k]===opt[z]);out.first_joint_strict={n:q.n,price:b,graph:"0x"+((g^R[i]^C[j])>>>0).toString(16),edges:e,empty:v,optimum:opt[z],witness:"0x"+((g^R[Math.floor(w/C.length)]^C[w%C.length])>>>0).toString(16)}}}}
    }
    if(e>q.E/2&&v>0){out.ratio_stationary.eligible++;let a=v,b=e-q.E/2,sc=a*e-b*v;if(best(a,b,row[i])===sc&&Math.max(best(a,b,col[j]),best(a,b,col[j^(C.length-1)]))===sc){out.ratio_stationary.both_stationary++;let opt=best(a,b,glob);if(opt>sc){out.ratio_stationary.joint_strict++;if(!out.first_ratio_joint_strict){let w=ee.findIndex((E,k)=>E>=0&&a*E-b*vv[k]===opt);out.first_ratio_joint_strict={n:q.n,graph:"0x"+((g^R[i]^C[j])>>>0).toString(16),a,b,e,v,gain:opt-sc,witness:"0x"+((g^R[Math.floor(w/C.length)]^C[w%C.length])>>>0).toString(16)}}}}}
   }
  }
  return opt;
 }
 for(const q of [q2,q3,q4]){
  let set=new Set;if(q.n<=3){for(let g=0;g<2**q.E;g++)set.add(q.canonical(g))}
  else {for(let j=0;j<80;j++)set.add(q.canonical(q.greedy()));for(let j=0;j<80;j++)set.add(q.canonical(rand()));for(const g of [0x1fef74dc,0xd91e53f5,0xe7dbe77e,0])set.add(q.canonical(g))}
  out.orbits[q.n]=set.size;for(const g of set)inspect(q,g);
 }
 for(let old=0;old<16;old++){
  if(old===15)continue;
  let g=0;for(let i=0;i<q4.E;i++){let [x,y]=q4.edges[i],axis=31-Math.clz32(x^y),keep;
   if(axis<2)keep=!!(old&q2.id[axis][x&3]);else keep=par(x^(x&(1<<axis)))===0;
   if(keep)g=(g|(1<<i))>>>0;
  }
  const base=inspect(q2,q2.canonical(old),false),padded=inspect(q4,q4.canonical(g),false);out.padding.orbit_pairs++;
  for(let i=0;i<prices.length;i++){ck(padded[i]===4*base[i]+8,"joint padded orbit optimum");out.padding.price_equalities++}
  for(let labels=0;labels<65536;labels+=17){
   let H=0;for(let i=0;i<q4.E;i++){let [x,y]=q4.edges[i],keep=Number(!!(g&(1<<i)))^(((labels>>x)^(labels>>y))&1);if(keep)H=(H|(1<<i))>>>0}
   let oldE=0,newE=0,oldV=0,newV=0,full=0,newFull=0;
   for(let i=0;i<q4.E;i++)if(H&(1<<i)){let [x,y]=q4.edges[i];if((x^y)<4)oldE++;else newE++}
   for(const f of q4.faces){let x=(H&f.mask)>>>0,k=pc(x);if(k===4)full++;if(f.i<2&&f.j>=2)ck(k&1,"mixed parity");else if(f.i>=2){ck(!(k&1),"new parity");if(!k)newV++;if(k===4)newFull++}else if(!k)oldV++}
   ck(newE===8+2*(newFull-newV),"new-row debt");out.padding.decompositions++;
   if(!full){out.padding.feasible++;for(const b of prices)ck(pc(H)-b*(oldV+newV)===oldE-b*oldV+8-(2+b)*newV,"price debt")}
  }
 }
 return out;
})();
function literalTerminal(){
const N=16,E=[],F=[];for(let i=0;i<4;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))E.push([x,x^(1<<i)]);
function eid(x,y){return E.findIndex(e=>e[0]===Math.min(x,y)&&e[1]===Math.max(x,y))}
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){let y=x^(1<<i),z=x^(1<<j),w=y^(1<<j);F.push([eid(x,y),eid(x,z),eid(y,w),eid(z,w)])}
const G=0x4b9697a9>>>0,H=0x69969d53>>>0;function count(g){const B=E.map((_,i)=>(g>>>i)&1);let e=B.reduce((a,b)=>a+b,0),empty=0,full=0;for(let q of F){let s=q.reduce((a,k)=>a+B[k],0);if(s===0)empty++;if(s===4)full++}return {e,empty,full,score:e-empty}}
function sw(m){let g=0;for(let i=0;i<E.length;i++){const [x,y]=E[i];if(((G>>>i)&1)^((m>>>x)&1)^((m>>>y)&1))g=(g|(1<<i))>>>0}return g}
let even=0,odd=0;for(let x=0;x<N;x++){let p=x.toString(2).split("1").length%2===0;if(p)odd|=1<<x;else even|=1<<x}
let max=[-1,-1,-1],feasible=[0,0,0],opts=[0,0,0],witness=[];for(let m=0;m<65536;m++){let g=sw(m),c=count(g);if(g===H)witness.push(m.toString(16));if(c.full)continue;for(let k=0;k<3;k++)if(k===2||!(m&(k===0?odd:even))){feasible[k]++;if(c.score>max[k]){max[k]=c.score;opts[k]=1}else if(c.score===max[k])opts[k]++}}
const report={G:count(G),H:count(H),even:even.toString(16),odd:odd.toString(16),max,feasible,opts,witness};if(max.join()!=="16,16,17"||opts[0]!==1||opts[1]!==1||report.G.e!==17||report.G.empty!==1||report.H.full!==0)throw Error("bad terminal witness");return report
}
report.independent_terminal=literalTerminal();
console.log(JSON.stringify(report,null,2));
