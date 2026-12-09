"use strict";
function replay(){
 const out={schema:1,graphs:{},row_networks:0,restricted_networks:0,independent_cut_checks:0,literal_replacements:0,cut_identity_checks:0,price_restriction_checks:0,flow_path_checks:0,short_path_checks:0,vacancy_routing_checks:0,vertex_load_checks:0,weighted_avoidance_checks:0,positive_vacancy_flows:0};
 const ok=(b,m)=>{if(!b)throw Error(m)},pc=x=>{let a=0;for(;x;x&=x-1)a++;return a};
 function cube(n){const E=[],I=new Map(),F=[],key=(x,y)=>Math.min(x,y)+":"+Math.max(x,y);
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){let y=x^(1<<i);I.set(key(x,y),E.length);E.push([x,y,i]);}
  const bit=(x,y)=>1n<<BigInt(I.get(key(x,y)));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){let y=x^(1<<i),z=x^(1<<j),w=y^(1<<j);F.push({i,j,mask:bit(x,y)|bit(x,z)|bit(y,w)|bit(z,w)});}return {E,F,bit};
 }
 function site(n,c,g,i){const V=Array.from({length:1<<n},(_,x)=>x).filter(x=>!(x>>i&1)),K=V.length,I=new Map(V.map((x,a)=>[x,a])),T=V.map(x=>!!(g&c.bit(x,x^(1<<i)))),P=V.map(x=>pc(x)&1),L=[],Z=[];
  for(let j=0;j<n;j++)if(j!==i)for(let x of V)if(!(x>>j&1)){let y=x^(1<<j),a=I.get(x),b=I.get(y),u=P[a]===0?a:b,v=P[a]===0?b:a,h=!!(g&c.bit(x,y)),k=!!(g&c.bit(x^(1<<i),y^(1<<i)));if(h&&k)L.push({u,v,j});if(!h&&!k)Z.push({u,v,j});}
  ok(L.every(e=>!T[e.u]||!T[e.v]),"square-free row");const z=Z.filter(e=>!T[e.u]&&!T[e.v]).length;ok(z===c.F.filter(f=>(f.i===i||f.j===i)&&!(g&f.mask)).length,"literal vacancy");return {K,V,T,P,L,Z,z,C:T.filter(t=>!t).length};
 }
 function flow(s,L,Z,D,mu){const {K,P}=s,N=K+2,src=K,snk=K+1,A=Array.from({length:N},()=>[]),arcs=[],inf=(K+1)*D+mu*Z.length+1;
  function add(u,v,cap,type,j=-1){let a={u,v,cap,res:cap,type,j,rev:A[v].length},b={u:v,v:u,cap:0,res:0,type:"reverse",j:-1,rev:A[u].length};A[u].push(a);A[v].push(b);arcs.push(a);}
  for(let x=0;x<K;x++)P[x]===0?add(src,x,D,"S"):add(x,snk,D,"T");for(let e of L)add(e.u,e.v,inf,"L",e.j);for(let e of Z)add(e.v,e.u,mu,"Z",e.j);
  let value=0;
  for(;;){let q=[src],prev=Array(N).fill(null);prev[src]=false;for(let h=0;h<q.length&&!prev[snk];h++)for(let a of A[q[h]])if(a.res>0&&prev[a.v]===null){prev[a.v]=a;q.push(a.v);}
   if(!prev[snk])break;let f=inf;for(let v=snk;v!==src;v=prev[v].u)f=Math.min(f,prev[v].res);for(let v=snk;v!==src;v=prev[v].u){let a=prev[v];a.res-=f;A[a.v][a.rev].res+=f;}value+=f;}
  ok(2*value<=K*D,"parity cut");const pos=arcs.map(a=>({...a,f:a.cap-a.res})),adj=Array.from({length:N},()=>[]);pos.forEach(a=>{ok(a.f>=0&&a.f<=a.cap,"capacity");adj[a.u].push(a);});
  let remaining=value,paths=[];while(remaining>0){let q=[src],pr=Array(N).fill(null);pr[src]=false;for(let h=0;h<q.length&&!pr[snk];h++)for(let a of adj[q[h]])if(a.f>0&&pr[a.v]===null){pr[a.v]=a;q.push(a.v);}
   ok(!!pr[snk],"decompose");let path=[],w=remaining;for(let v=snk;v!==src;v=pr[v].u){path.push(pr[v]);w=Math.min(w,pr[v].f);}path.reverse();for(let a of path)a.f-=w;let zs=path.filter(a=>a.type==="Z").length,ls=path.filter(a=>a.type==="L").length;ok(ls===zs+1&&path[0].type==="S"&&path[path.length-1].type==="T","alternation");paths.push({w,path,zs});remaining-=w;out.flow_path_checks++;}
  return {value,paths};
 }
 function literalOpt(s,L,Z,D,mu){let best=Infinity;for(let b=0;b<1<<s.K;b++)if(L.every(e=>!(b>>e.u&1)||!(b>>e.v&1))){let c=s.K-pc(b),z=Z.filter(e=>!(b>>e.u&1)&&!(b>>e.v&1)).length;best=Math.min(best,D*c+mu*z);out.independent_cut_checks++;}return best;}
 function assess(s,paths,D,mu,cut,an,ad,n,S){const {K,P,T,Z}=s,src=K,snk=K+1,inside=x=>x===src?true:x===snk?false:P[x]===0?T[x]:!T[x];
  let value=0,Zmass=0,Lmass=0,back=0,forward=0,goodVac=0,badVac=0;const vz=new Map(),loads=Array(n).fill(0),incoming=Array(K).fill(0),flowArcs=new Map();
  for(let {w,path,zs} of paths){value+=w;Zmass+=w*zs;Lmass+=w*(zs+1);let f=0,b=0,vacs=[];
   for(let a of path){let key=a.u+":"+a.v;flowArcs.set(key,(flowArcs.get(key)||0)+w);ok(flowArcs.get(key)<=a.cap,"decomposed capacity");if(a.j>=0){ok(!S.has(a.j),"forbidden axis");loads[a.j]+=w;}if(a.v<K)incoming[a.v]+=w;let aa=inside(a.u),bb=inside(a.v);
    if(aa&&!bb){f++;ok(a.type!=="L","forward L cut");if(a.type==="Z"){vacs.push(key);vz.set(key,(vz.get(key)||0)+w);}}if(!aa&&bb)b++;}
   ok(f===b+1,"path crossing balance");back+=b*w;forward+=f*w;for(let key of vacs){if(b===0){goodVac+=w;ok(T[path[0].v]&&T[path[path.length-1].u],"retained terminals");}else badVac+=w;}
  }
  ok(Lmass===value+Zmass&&Zmass<=mu*Z.length,"site mass");ok(ad*(Lmass+Zmass)<=ad*K*D/2+4*an*K*D,"uniform mass");
  const gap=cut-value,slack=cut-forward;ok(slack>=0&&gap===slack+back,"cut gap");ok(badVac<=2*back&&mu*s.z-goodVac<=2*gap,"vacancy routing debt");
  if(goodVac>0)out.positive_vacancy_flows++;for(let x=0;x<K;x++){ok(incoming[x]<=D+mu*(n-1),"vertex throughput");out.vertex_load_checks++;}for(let v of vz.values())ok(v<=mu,"vacancy capacity");out.cut_identity_checks++;out.vacancy_routing_checks++;return {value,gap,loads};
 }
 const prices=[[0,1],[1,4],[1,1],[3,2]];
 for(let n=2;n<=5;n++){const c=cube(n),gs=new Set(),valid=g=>c.F.every(f=>(g&f.mask)!==f.mask);
  if(n<=3){for(let b=0;b<1<<c.E.length;b++)if(valid(BigInt(b)))gs.add(BigInt(b));}else{let seed=123456789+n;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};gs.add(0n);for(let k=0;k<(n===4?40:24);k++){let order=c.E.map((_,i)=>i);for(let j=order.length-1;j>0;j--){let h=rng()%(j+1);[order[j],order[h]]=[order[h],order[j]];}let g=0n;for(let h of order){let a=g|(1n<<BigInt(h));if(valid(a))g=a;}gs.add(g);let a=g;for(let h of order.slice(0,5))a&=~(1n<<BigInt(h));gs.add(a);}if(n===4)gs.add(0x4b9697a9n);if(n===5)gs.add(0xb6df79ef7a97e95cbff4n);}
  out.graphs[n]=gs.size;for(let g of gs){ok(valid(g),"input");for(let i=0;i<n;i++){const s=site(n,c,g,i),axes=Array.from({length:n},(_,j)=>j).filter(j=>j!==i);
   if(n<=3){let old=0n;for(let x of s.V)old|=c.bit(x,x^(1<<i));for(let b=0;b<1<<s.K;b++){let h=g&~old;for(let a=0;a<s.K;a++)if(b>>a&1)h|=c.bit(s.V[a],s.V[a]^(1<<i));let independent=s.L.every(e=>!(b>>e.u&1)||!(b>>e.v&1));ok(valid(h)===independent,"literal replacement");if(independent)ok(c.F.filter(f=>(f.i===i||f.j===i)&&!(h&f.mask)).length===s.Z.filter(e=>!(b>>e.u&1)&&!(b>>e.v&1)).length,"literal replacement vacancy");out.literal_replacements++;}}
   const subsets=[[]];if(n>=3)for(let j of axes)subsets.push([j]);if(n>=4)for(let a=0;a<axes.length;a++)for(let b=a+1;b<axes.length;b++)subsets.push([axes[a],axes[b]]);
   for(let [an,ad] of prices){out.row_networks++;for(let sub of subsets){const S=new Set(sub),m=n-sub.length,D=ad*(n-1)*(m-1),mu=4*an*(m-1),hi=4*an*(n-1),L=s.L.filter(e=>!S.has(e.j)),Z=s.Z.filter(e=>!S.has(e.j)),z=Z.filter(e=>!s.T[e.u]&&!s.T[e.v]).length;
    const low=flow(s,L,Z,D,mu),high=hi===mu?low:flow(s,L,Z,D,hi),cut=D*s.C+mu*s.z,def=D*s.C+hi*z-high.value;
    ok(def>=0,"restricted deficit");ok(cut-low.value<=def+mu*(s.z-z)+(hi-mu)*(Z.length-z),"price restriction");
    if(n<=4){ok(low.value===literalOpt(s,L,Z,D,mu),"low independent optimum");if(hi!==mu)ok(high.value===literalOpt(s,L,Z,D,hi),"high independent optimum");}
    const f=assess(s,low.paths,D,mu,cut,an,ad,n,S);ok(f.value===low.value,"path value");out.restricted_networks++;out.price_restriction_checks++;
    for(let r of [1,2,4]){const short=low.paths.filter(p=>p.zs<r),t=assess(s,short,D,mu,cut,an,ad,n,S);ok((low.value-t.value)*r<=mu*Z.length,"trimming loss");ok(short.every(p=>p.path.length-2<=2*r-1),"short length");out.short_path_checks++;}
    const weights=axes.map(j=>[j,S.has(j)?3:1]),cost=weights.reduce((v,[j,w])=>v+w*f.loads[j],0),sum=weights.reduce((v,[j,w])=>v+w,0);ok(2*ad*(sub.length+1)*cost<=sum*(ad+8*an)*s.K*D,"weighted avoidance");out.weighted_avoidance_checks++;
   }}
  }}}
 return out;
}
console.log(JSON.stringify(replay()));
