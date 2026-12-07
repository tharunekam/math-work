function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
// All coordinates are cube roots. The packed sort keys are exact nonnegative integers.
function primitiveRectangles(H,p,begin,end){
  const radix=2**Math.ceil(Math.log2(H+1));
  if(!Number.isSafeInteger(Math.floor((H**3-1)/p)*radix+H))throw Error("unsafe key width");
  const cube=Array.from({length:H+1},(_,a)=>a**3);
  const residues=Array.from({length:p},(_,a)=>a**3%p);
  const reverse=new Int32Array(p).fill(-1);
  residues.forEach((r,i)=>{if(reverse[r]!==-1)throw Error("cube map is not bijective");reverse[r]=i;});
  const tally={pairs:0,distinctGaps:0,multiplicity3:0,maxMultiplicity:0,distinctStrips:0};
  const edges=[],logs=[];
  for(let k=begin;k<end;k++){
    const buf=[];
    for(let a=1;a<H;a++){
      let b0=reverse[(residues[a%p]+k)%p];
      let b=b0+p*(1+Math.floor((a-b0)/p));
      for(;b<=H;b+=p)buf.push(((cube[b]-cube[a]-k)/p)*radix+a);
    }
    const v=Float64Array.from(buf).sort();tally.pairs+=v.length;let count=0;
    for(let i=0,j;i<v.length;i=j){
      const gapClass=Math.floor(v[i]/radix);
      for(j=i+1;j<v.length&&Math.floor(v[j]/radix)===gapClass;j++){}
      const n=j-i;tally.distinctGaps++;tally.maxMultiplicity=Math.max(n,tally.maxMultiplicity);
      if(n<2)continue;if(n>=3)tally.multiplicity3++;
      const reps=[],gap=p*gapClass+k;
      for(let t=i;t<j;t++){
        const a=v[t]-gapClass*radix,r=cube[a]+gap,b=Math.round(Math.cbrt(r));
        if(!Number.isInteger(a)||!(a<b&&b<=H)||cube[b]!==r)throw Error("packed-pair mismatch");
        reps.push([a,b]);
      }
      for(let a=0;a<n;a++)for(let j=a+1;j<n;j++){
        const [u,v]=reps[a],[w,z]=reps[j];
        if(v>=w||gcdNumber(gcdNumber(u,v),gcdNumber(w,z))!==1)continue;
        edges.push([u,v,w,z]);count++;tally.distinctStrips++;
      }
    }
    logs.push([k,v.length,count]);
  }
  return {H,p,begin,end,tally,edges,logs};
}
function rationalCycles(rects,H){
 const radix=H+1,adj=[],vals=[],ids=new Map();
 function vertex(a,b){const g=gcdNumber(a,b),key=a/g*radix+b/g;
   if(!ids.has(key)){ids.set(key,vals.length);adj.push([]);vals.push(key);}return ids.get(key);}
 function link(a,b,den){const u=vertex(a,den),v=vertex(b,den);if(u===v)throw Error("loop");adj[u].push(v);adj[v].push(u);}
 for(const [a,b,c,d] of rects){link(b,c,a);link(a,d,b);link(a,d,c);link(b,c,d);}
 let edges=0,maxDegree=0;
 for(let i=0;i<adj.length;i++){const a=adj[i];a.sort((x,y)=>x-y);let n=0;for(const v of a)if(!n||v!==a[n-1])a[n++]=v;a.length=n;edges+=n;maxDegree=Math.max(n,maxDegree);}
 const rank=(a,b)=>adj[a].length-adj[b].length||a-b;
 const marks=new Int32Array(adj.length).fill(-1),first=new Int32Array(adj.length);let paths=0,cycles=0;
 const out={height:H,rectangles:rects.length,vertices:vals.length,edges:edges/2,maxDegree,paths:0,cycles:0,distinct_counts:{},witnesses:[]};
 function decode(v){const k=vals[v];return [BigInt(Math.floor(k/radix)),BigInt(k%radix)];}
 function test(v,w,u,j){
  cycles++;const roots=[v,w,u,j].map(decode);
  let den=1n;for(const r of roots)den=den/gcdBig(den,r[1])*r[1];
  const [X,Z,Y,T]=roots.map(([a,b])=>a*(den/b));
  const xs=[den,X,Z],ys=[den,Y,T],grid=[];for(const x of xs)for(const y of ys){const n=x**3n+y**3n-den**3n;if(n<=0n)throw Error("invalid graph edge");const t=rootFloor(n,3);if(t**3n!==n)throw Error("uncertified edge");grid.push(t);}
  const distinct=new Set(grid).size;out.distinct_counts[distinct]=(out.distinct_counts[distinct]||0)+1;
  if(distinct===9)out.witnesses.push({roots:grid.map(String),scale:String(den)});
 }
 for(let v=0;v<adj.length;v++){
  const more=new Map();
  for(const u of adj[v])if(rank(u,v)<0)for(const w of adj[u])if(rank(w,v)<0){
    paths++;
    if(marks[w]!==v){marks[w]=v;first[w]=u;continue;}
    test(v,w,u,first[w]);
    if(!more.has(w))more.set(w,[]);const seen=more.get(w);for(const j of seen)test(v,w,u,j);seen.push(u);
  }
 }
 out.paths=paths;out.cycles=cycles;return out;
}// The fibre at a/b consists of rational X,Y with Y^3-X^3=a^3-b^3.
// A common positive neighbour v of two centres is supplied by X/b=v on both fibres.
function fibreExplore(rectangles,H,minDegree,coeff){
 const radix=H+1,initial=new Map();
 function id(n,d){const g=gcdNumber(n,d);return (n/g)*radix+d/g;}
 function edge(c,u,w,p){
  if(c<=p)return;const key=id(c,p);let adj=initial.get(key);if(!adj){adj=new Map();initial.set(key,adj);}
  adj.set(id(u,p),[u,w,p]);
 }
 for(const [a,b,c,d] of rectangles){for(const [x,y,z,p] of [[b,c,d,a],[a,d,c,b],[a,d,b,c],[b,c,a,d]]){edge(x,y,z,p);edge(y,x,z,p);}}
 function norm(t){let g=t.reduce(gcdBig,0n);if(!g)throw Error("zero");if((t[2]||t[0])<0n)g=-g;return t.map(x=>x/g);}
 const O=[1n,1n,0n],rat=(n,d)=>{let g=gcdBig(n,d);return (n/g).toString()+"/"+(d/g).toString();};
 function fibre(D){
  const tri=(u,v,w)=>u[0]*v[0]*w[0]-u[1]*v[1]*w[1]+D*u[2]*v[2]*w[2];
  const neg=u=>u[2]===0n?O:[-u[1],-u[0],u[2]];
  function add(u,v){if(!u[2])return v;if(!v[2])return u;
   let w;if(u.every((t,i)=>t===v[i])){
     if(u.includes(0n))return neg(u);
     const a=norm([-(u[1]**2n),-(u[0]**2n),0n]),A=tri(a,a,a),B=3n*tri(u,a,a);
     w=u.map((s,i)=>A*s-B*a[i]);
   }else{const A=tri(u,u,v),B=tri(u,v,v);w=u.map((s,i)=>B*s-A*v[i]);}
   return neg(norm(w));
  }
  return{add,neg,tri};
 }
 const shared=new Map(),pairs=new Map(),out={H,minDegree,coeff,centres:0,seed_fibre_points:0,formal_combinations:0,
  distinct_positive_edges:0,retained_shared_neighbours:0,centre_pair_neighbour_incidents:0,four_cycles:0,witnesses:[]};
 const centreVals=[];
 function recordCycle(c,d,v,w){
  const roots=[centreVals[c],centreVals[d],v,w].map(s=>s.split("/").map(BigInt));
  let q=1n;for(const [,b] of roots)q=q/gcdBig(q,b)*b;
  const [a,b,s,t]=roots.map(([n,k])=>n*(q/k));const arr=[];
  for(const x of [q,a,b])for(const y of [q,s,t]){
   const n=x**3n+y**3n-q**3n;if(n<=0n)throw Error("bad sign");const z=rootFloor(n,3);if(z**3n!==n)throw Error("edge mismatch");arr.push(z);
  }out.four_cycles++;if(new Set(arr).size===9)out.witnesses.push(arr.map(String));
 }
 for(const [key,adj] of initial){if(adj.size<minDegree)continue;
  const a=BigInt(Math.floor(key/radix)),b=BigInt(key%radix),D=a**3n-b**3n,G=fibre(D),c=centreVals.length;
  centreVals.push(rat(a,b));out.centres++;
  const points=[[b,a,1n],...[...adj.values()].map(([u,w,p])=>norm([b*BigInt(u),b*BigInt(w),BigInt(p)]))];
  out.seed_fibre_points+=points.length;
  const mult=points.map(P=>{const list=[O,P];for(let i=2;i<=coeff;i++)list.push(G.add(list[i-1],P));return list;});
  const nodes=new Set();
  function consider(P){
   if(P[2]===0n)return;
   if(P[0]<0n&&P[1]<0n)P=G.neg(P);if(P[0]<=0n||P[1]<=0n)return;
   if(G.tri(P,P,P)!==0n)throw Error("invalid point");
   const v=rat(P[0],b*P[2]);if(v==="1/1"||v===centreVals[c])return;nodes.add(v);
  }
  for(let i=0;i<points.length;i++){
   for(let h=1;h<=coeff;h++)consider(mult[i][h]);
   for(let j=i+1;j<points.length;j++)for(let h=1;h<=coeff;h++)for(let k=1;k<=coeff;k++){
     consider(G.add(mult[i][h],mult[j][k]));consider(G.add(mult[i][h],G.neg(mult[j][k])));out.formal_combinations+=2;
   }
  }
  out.distinct_positive_edges+=nodes.size;
  for(const v of nodes){const prior=shared.get(v);if(prior!==undefined){
    const list=typeof prior==="number"?[prior]:prior;
    if(typeof prior==="number")out.retained_shared_neighbours++;
    for(const j of list){
     out.centre_pair_neighbour_incidents++;const pair=c*16777216+j;
     const first=pairs.get(pair);
     if(first===undefined)pairs.set(pair,[v]);else{for(const w of first)recordCycle(c,j,v,w);first.push(v);}
    }list.push(c);shared.set(v,list);
   }else shared.set(v,c);}
 }
 out.neighbour_vertices=shared.size;return out;
}
const args=process.argv.slice(2),mode=args[0],H=Number(args[1]),p=Number(args[2]);
const rect=[];for(let j=0;j<p;j+=600){const r=primitiveRectangles(H,p,j,Math.min(p,j+600));rect.push(...r.edges);}
const result=mode==='cycles'?rationalCycles(rect,H):fibreExplore(rect,H,Number(args[3]),Number(args[4]));
console.log(JSON.stringify(result,null,2));
