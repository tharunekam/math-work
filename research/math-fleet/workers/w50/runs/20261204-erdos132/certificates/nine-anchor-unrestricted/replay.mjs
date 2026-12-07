import {readFileSync,readdirSync} from "node:fs";
import {join,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {isDeepStrictEqual as same} from "node:util";

function makeCandidates(pattern, solution, sites, uniqueNew, maxColours = 7) {
  if (pattern.length !== sites*(sites-1)/2) throw Error("incorrect edge-word length");
  // Elements of the number field are interned coefficient vectors divided by a positive integer.
  const gcd = (a,b) => { a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; };
  function fraction(n,d=1n) {
    if(!d) throw Error("zero denominator");
    if(!n) return [0n,1n];
    const g=gcd(n,d)*(d<0n?-1n:1n);
    return [n/g,d/g];
  }
  function read(s){const p=String(s).split("/");return fraction(BigInt(p[0]),BigInt(p[1]||1));}
  const fmul=(x,y)=>fraction(x[0]*y[0],x[1]*y[1]);
  const fsub=(x,y)=>fraction(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
  const fdiv=(x,y)=>fraction(x[0]*y[1],x[1]*y[0]);
  // The irreducible input polynomial is monic and given constant coefficient first.
  const poly=solution.f?solution.f.map(read):[[0n,1n],[1n,1n]],d=poly.length-1;
  const basis=Array(d).fill(0n),values=[],pool=new Map(),sumCache=new Map(),mulCache=new Map(),negCache=new Map(),invCache=new Map();
  function intern(a,b=1n) {
    if(!b) throw Error("division by zero");
    let g=b; for(const v of a) g=gcd(g,v);
    g=b<0n?-g:g;
    const n=a.map(v=>v/g),den=b/g,key=n.join(",")+"/"+den;
    if(pool.has(key))return pool.get(key);
    const id=values.length;pool.set(key,id);values.push([n,den]);return id;
  }
  function from(v) {
    const a=(Array.isArray(v)?v:[v]).map(read);
    let den=1n;
    for(const item of a)den=den/gcd(den,item[1])*item[1];
    const n=[...basis];for(let i=0;i<a.length;i++)n[i]=a[i][0]*(den/a[i][1]);
    return intern(n,den);
  }
  const zero=from("0"),one=from("1"),half=from("1/2"),two=from("2");
  const key=(i,j)=>i<=j?i+","+j:j+","+i;
  function add(i,j) {
    if(i===zero)return j;if(j===zero)return i;const k=key(i,j);
    if(sumCache.has(k))return sumCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];
    const v=intern(a.map((n,t)=>n*e+c[t]*b),b*e);
    sumCache.set(k,v);return v;
  }
  function neg(i) {
    if(!negCache.has(i)){let [a,b]=values[i];const v=intern(a.map(x=>-x),b);negCache.set(i,v);negCache.set(v,i);}
    return negCache.get(i);
  }
  const sub=(i,j)=>add(i,neg(j));
  function mul(i,j) {
    if(i===zero||j===zero)return zero;if(i===one)return j;if(j===one)return i;
    const k=key(i,j);if(mulCache.has(k))return mulCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];let den=b*e;
    const n=Array(2*d-1).fill(0n);
    for(let u=0;u<d;u++)for(let v=0;v<d;v++)n[u+v]+=a[u]*c[v];
    for(let t=n.length-1;t>=d;t--){
      if(!n[t])continue;const top=n[t];
      let l=1n;for(let u=0;u<d;u++)l=l/gcd(l,poly[u][1])*poly[u][1];
      if(l!==1n){for(let u=0;u<t;u++)n[u]*=l;den*=l;}
      for(let u=0;u<d;u++)n[t-d+u]-=top*poly[u][0]*(l/poly[u][1]);
      n[t]=0n;
    }
    const v=intern(n.slice(0,d),den);mulCache.set(k,v);return v;
  }
  // Inversion solves the multiplication matrix over Q, then checks the product in the field.
  function inv(i) {
    if(i===zero) throw Error("singular element");
    if(invCache.has(i))return invCache.get(i);
    const mat=Array.from({length:d},(_,r)=>Array.from({length:d+1},(_,j)=>[r===0&&j===d?1n:0n,1n]));
    for(let c=0;c<d;c++){
      const v=[...basis];v[c]=1n;
      const [num,den]=values[mul(i,intern(v))];
      for(let r=0;r<d;r++)mat[r][c]=fraction(num[r],den);
    }
    for(let c=0;c<d;c++) {
      let r=c;while(r<d&&!mat[r][c][0])r++;
      if(r===d)throw Error("singular polynomial basis");
      [mat[r],mat[c]]=[mat[c],mat[r]];
      const pivot=mat[c][c];for(let t=c;t<=d;t++)mat[c][t]=fdiv(mat[c][t],pivot);
      for(let j=0;j<d;j++)if(j!==c){const scale=mat[j][c];for(let u=c;u<=d;u++)mat[j][u]=fsub(mat[j][u],fmul(scale,mat[c][u]));}
    }
    const v=from(mat.map(row=>row[d].join("/")));
    if(mul(i,v)!==one)throw Error("inverse check");
    invCache.set(i,v);return v;
  }
  const div=(i,j)=>mul(i,inv(j));
  // Reconstruct the full squared-distance matrix, Gram metric and every old point.
  const lengths=solution.lengths.map(from),old=new Set(lengths),budget=maxColours-old.size;
  const D=Array.from({length:sites},()=>Array(sites).fill(zero));
  let cursor=0;
  for(let i=0;i<sites;i++)for(let j=i+1;j<sites;j++)D[i][j]=D[j][i]=lengths[pattern[cursor++]];
  const G=D.map((row,i)=>row.map((v,j)=>mul(half,sub(add(D[0][i],D[0][j]),v))));
  let a,b,A,Bold,Cross,H;
  outer:for(a=1;a<sites;a++)for(b=a+1;b<sites;b++){A=G[a][a];Bold=G[b][b];Cross=G[a][b];H=sub(mul(A,Bold),mul(Cross,Cross));if(H!==zero)break outer;}
  const pts=Array.from({length:sites},(_,j)=>[div(sub(mul(Bold,G[a][j]),mul(Cross,G[b][j])),H),div(sub(mul(A,G[b][j]),mul(Cross,G[a][j])),H)]);
  const dotRow=(p,q)=>add(mul(p[0],q[0]),mul(p[1],q[1]));
  const metric=p=>[add(mul(A,p[0]),mul(Cross,p[1])),add(mul(Cross,p[0]),mul(Bold,p[1]))];
  const difference=(p,q)=>[sub(p[0],q[0]),sub(p[1],q[1])];
  const d2=(p,q)=>{let u=difference(p,q);return dotRow(metric(u),u);};
  for(let i=0;i<sites;i++)for(let j=0;j<sites;j++)if(d2(pts[i],pts[j])!==D[i][j])throw Error("incorrect base realization");
  // A circumcentre or a location determined by three old lengths exhausts the candidates.
  const triples=[];
  for(let i=0;i<sites;i++)for(let j=i+1;j<sites;j++)for(let k=j+1;k<sites;k++){
    const l=metric(difference(pts[j],pts[i])),r=metric(difference(pts[k],pts[i]));
    const det=sub(mul(l[0],r[1]),mul(l[1],r[0]));if(det===zero)continue;
    triples.push({i,j,k,mask:(1<<i)|(1<<j)|(1<<k),l,r,invDet:inv(det)});
  }
  // A designated new matching colour occurs only once at a candidate, increasing the old-anchor count.
  let todo=[];const pop=v=>v.toString(2).replaceAll("0","").length;
  for(let v=0;v<(1<<sites);v++)if(pop(v)===sites-2*budget+(uniqueNew?1:0))todo.push(v);
  const anchors=[];
  while(todo.length){
    let best=null,score=0;
    for(const tri of triples){const n=todo.filter(m=>(m&tri.mask)===tri.mask).length;if(n>score){best=tri;score=n;}}
    if(!best)throw Error("insufficient noncollinearity");anchors.push(best);
    todo=todo.filter(m=>(m&best.mask)!==best.mask);
  }
  function findChart(tr) {
    const u=mul(half,sub(D[0][tr.j],D[0][tr.i])),v=mul(half,sub(D[0][tr.k],D[0][tr.i]));
    const center=[mul(tr.invDet,sub(mul(tr.r[1],u),mul(tr.l[1],v))),mul(tr.invDet,sub(mul(tr.l[0],v),mul(tr.r[0],u)))];
    const u1=mul(mul(tr.invDet,half),tr.r[1]),u2=neg(mul(mul(tr.invDet,half),tr.r[0]));
    const v1=neg(mul(mul(tr.invDet,half),tr.l[1])),v2=mul(mul(tr.invDet,half),tr.l[0]);
    return {pins:[tr.i,tr.j,tr.k],center,U:lengths.map(x=>[mul(u1,x),mul(u2,x)]),V:lengths.map(x=>[mul(v1,x),mul(v2,x)])};
  }
  const charts=anchors.map(findChart);
  const centers=triples.map(t=>({pins:[t.i,t.j,t.k],center:findChart(t).center}));
  // Transfer exact field coordinates to the integral basis β=Sα.
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const S=poly.reduce((s,f)=>lcm(s,f[1]),1n);
  const B=d===1?0n:-poly[1][0]*(S/poly[1][1]),C=d===1?2n:-poly[0][0]*(S*S/poly[0][1]);
  const basisInteger=i=>{let [v,a]=values[i];let top=[v[0]*S,v[1]||0n],den=a*S,g=top.reduce((t,z)=>gcd(t,z),den);return [top.map(z=>z/g),den/g]};
  const allP=pts.concat(centers.map(c=>c.center),charts.flatMap(c=>[...c.U,...c.V])).flat();
  const common=items=>items.reduce((v,i)=>lcm(v,basisInteger(i)[1]),1n);
  const P=common(allP),GD=common([A,Bold,Cross]),M=P*P*GD,Dm=lcm(M,common(lengths)), mult=Dm/M;
  const encode=(i,den)=>{const [v,b]=basisInteger(i);if(den%b)throw Error("bad scale");return v.map(z=>(z*(den/b)).toString())};
  const point=xy=>xy.flatMap(i=>encode(i,P));
  return {n:sites,word:pattern.join(""),degree:d,betaTrace:String(B),betaConstant:String(C),basisMultiple:String(S),
    pointDen:String(P),metricDen:String(GD),distDen:String(Dm),distanceMultiplier:String(mult),
    metric:[A,Cross,Bold].map(i=>encode(i,GD)),lens:lengths.map(i=>encode(i,Dm)),old:pts.map(point),
    centers:centers.map(c=>[...c.pins,point(c.center)]),
    anchors:charts.map(c=>({pins:c.pins,center:point(c.center),U:c.U.map(point),V:c.V.map(point)}))};
}

function fullcharts(c,gen,ver){let sol={lengths:c.lens.map(v=>v.slice(0,c.degree).map(x=>x+"/"+c.distDen))};if(c.degree===2)sol.f=[String(-BigInt(c.betaConstant)),String(-BigInt(c.betaTrace)),"1"];let out={id:c.id,...gen([...c.word].map(Number),sol,9,false,7),profiles:[],missing:[]};let check=ver(out);return [out,check]}

function generateCoveredSites(c){
 const tr=BigInt(c.betaTrace),co=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(p=>p.map(BigInt)),k=c.lens.length,budget=7-k;
 const K=(a,b)=>[(a[0]*b[0]+co*a[1]*b[1]),a[0]*b[1]+a[1]*b[0]+tr*a[1]*b[1]];
 const old=c.old.map(x=>x.map(BigInt)),lens=c.lens.map(x=>x.join(",")),key=p=>p.join(","),
  codes=new Map(lens.map((p,i)=>[p,i])),olds=new Set(old.map(key)),members=new Map(c.profiles.map((row,i)=>[key(row.p),i])),missing=new Map(c.missing.map((p,i)=>[key(p),i]));
 if(members.size!==c.profiles.length||new Set(lens).size!==k)throw Error("duplicate input: "+c.id);
 const dist=(a,b)=>{let dx=[a[0]-b[0],a[1]-b[1]],dy=[a[2]-b[2],a[3]-b[3]],l=K(g[0],K(dx,dx)),mid=K(g[1],K(dx,dy)),r=K(g[2],K(dy,dy));return [(l[0]+2n*mid[0]+r[0])*m,(l[1]+2n*mid[1]+r[1])*m];};
 let cursor=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(key(dist(old[i],old[j]))!==lens[+c.word[cursor++]])throw Error("old matrix "+c.id);

 const encoded=(x)=>x.map(BigInt);
 const mins=new Set(c.centers.map(t=>t.slice(0,3).join(",")));
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let h=j+1;h<9;h++){
  let v=old[j].map((a,l)=>a-old[i][l]),w=old[h].map((a,l)=>a-old[i][l]),u=K(v.slice(0,2),w.slice(2)),z=K(v.slice(2),w.slice(0,2));
  let independent=u.some((a,l)=>a!==z[l]);if(independent!==mins.has([i,j,h].join(",")))throw Error("missing noncollinear triple "+c.id);
 }
 for (const [i,j,h,pc] of c.centers){const p=encoded(pc),d=key(dist(p,old[i]));if(d!==key(dist(p,old[j]))||d!==key(dist(p,old[h])))throw Error("wrong circumcenter "+c.id)}
 for(const t of c.anchors){let [i,j,h]=t.pins,cc=t.center.map(BigInt);if(!mins.has(t.pins.join(",")))throw Error("degenerate anchor "+c.id);
  for(let f=0;f<2;f++)for(let l=0;l<k;l++){let p=(f?t.V:t.U)[l].map((x,b)=>BigInt(x)+cc[b]),v=dist(p,old[i]),w=dist(p,old[j]),g=dist(p,old[h]);for(let e=0;e<2;e++){if(v[e]-w[e]!==(f?0n:BigInt(c.lens[l][e]))||v[e]-g[e]!==(f?BigInt(c.lens[l][e]):0n))throw Error("wrong polar chart "+c.id);}}
 }
 const masks=c.anchors.map(t=>t.pins.reduce((s,i)=>s|(1<<i),0)),needed=9-2*budget;
 for(let mask=0;mask<512;mask++){if(mask.toString(2).replaceAll("0","").length<needed)continue;if(!masks.some(v=>(v&mask)===v))throw Error("lost chosen anchor cover "+c.id)}
 let marked=new Set(),visited=new Map(),trials=0;
 function test(p){
  trials++;const id=key(p);if(olds.has(id)||visited.has(id))return;
  const stats=Array(k).fill(0),extras=new Map();for(let j=0;j<9;j++){const val=key(dist(p,old[j])),ix=codes.get(val);if(ix!==undefined){stats[ix]++;continue}const pos=extras.get(val)||[];pos.push(j);extras.set(val,pos);if(extras.size>budget){visited.set(id,false);return}};
  let code=c.profiles.length;c.profiles.push({p:p.map(String),old:stats,single:[...extras].flatMap(([q,positions])=>{if(positions.length!==1)return [];if(!missing.has(q)){missing.set(q,c.missing.length);c.missing.push(q.split(","))}return [[missing.get(q),positions[0]]];})});members.set(id,code);
  let want=c.profiles[code],singles=[...extras].flatMap(([v,arr])=>arr.length===1?[[missing.get(v),arr[0]]]:[]).map(q=>q.join(",")).sort();
  if(key(stats)!==key(want.old)||JSON.stringify(singles)!==JSON.stringify(want.single.map(q=>q.join(",")).sort()))throw Error("bad exact histogram or singleton "+c.id);
  marked.add(code);visited.set(id,true);
 }
 for(const t of c.centers)test(t[3].map(BigInt));for(const a of c.anchors){const center=a.center.map(BigInt),u=a.U.map(p=>p.map(BigInt)),v=a.V.map(p=>p.map(BigInt));for(let i=0;i<k;i++)for(let j=0;j<k;j++)for(let l=0;l<k;l++)test(center.map((p,h)=>p+u[i][h]-u[j][h]+v[i][h]-v[l][h]))}
 if(marked.size!==c.profiles.length)throw Error("unattained listed site "+c.id);
 return {id:c.id,trials,distinct_new_positions:visited.size,admissible:marked.size};
}

function auditListedSites(c){
 const tr=BigInt(c.betaTrace),co=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(p=>p.map(BigInt)),k=c.lens.length,budget=7-k;
 const K=(a,b)=>[(a[0]*b[0]+co*a[1]*b[1]),a[0]*b[1]+a[1]*b[0]+tr*a[1]*b[1]];
 const old=c.old.map(x=>x.map(BigInt)),lens=c.lens.map(x=>x.join(",")),key=p=>p.join(","),
  codes=new Map(lens.map((p,i)=>[p,i])),olds=new Set(old.map(key)),members=new Map(c.profiles.map((row,i)=>[key(row.p),i])),missing=new Map(c.missing.map((p,i)=>[key(p),i]));
 if(members.size!==c.profiles.length||new Set(lens).size!==k)throw Error("duplicate input: "+c.id);
 const dist=(a,b)=>{let dx=[a[0]-b[0],a[1]-b[1]],dy=[a[2]-b[2],a[3]-b[3]],l=K(g[0],K(dx,dx)),mid=K(g[1],K(dx,dy)),r=K(g[2],K(dy,dy));return [(l[0]+2n*mid[0]+r[0])*m,(l[1]+2n*mid[1]+r[1])*m];};
 let cursor=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(key(dist(old[i],old[j]))!==lens[+c.word[cursor++]])throw Error("old matrix "+c.id);

 const encoded=(x)=>x.map(BigInt);
 const mins=new Set(c.centers.map(t=>t.slice(0,3).join(",")));
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let h=j+1;h<9;h++){
  let v=old[j].map((a,l)=>a-old[i][l]),w=old[h].map((a,l)=>a-old[i][l]),u=K(v.slice(0,2),w.slice(2)),z=K(v.slice(2),w.slice(0,2));
  let independent=u.some((a,l)=>a!==z[l]);if(independent!==mins.has([i,j,h].join(",")))throw Error("missing noncollinear triple "+c.id);
 }
 for (const [i,j,h,pc] of c.centers){const p=encoded(pc),d=key(dist(p,old[i]));if(d!==key(dist(p,old[j]))||d!==key(dist(p,old[h])))throw Error("wrong circumcenter "+c.id)}
 for(const t of c.anchors){let [i,j,h]=t.pins,cc=t.center.map(BigInt);if(!mins.has(t.pins.join(",")))throw Error("degenerate anchor "+c.id);
  for(let f=0;f<2;f++)for(let l=0;l<k;l++){let p=(f?t.V:t.U)[l].map((x,b)=>BigInt(x)+cc[b]),v=dist(p,old[i]),w=dist(p,old[j]),g=dist(p,old[h]);for(let e=0;e<2;e++){if(v[e]-w[e]!==(f?0n:BigInt(c.lens[l][e]))||v[e]-g[e]!==(f?BigInt(c.lens[l][e]):0n))throw Error("wrong polar chart "+c.id);}}
 }
 const masks=c.anchors.map(t=>t.pins.reduce((s,i)=>s|(1<<i),0)),needed=9-2*budget;
 for(let mask=0;mask<512;mask++){if(mask.toString(2).replaceAll("0","").length<needed)continue;if(!masks.some(v=>(v&mask)===v))throw Error("lost chosen anchor cover "+c.id)}
 let marked=new Set(),visited=new Map(),trials=0;
 function test(p){
  trials++;const id=key(p);if(olds.has(id)||visited.has(id))return;
  const stats=Array(k).fill(0),extras=new Map();for(let j=0;j<9;j++){const val=key(dist(p,old[j])),ix=codes.get(val);if(ix!==undefined){stats[ix]++;continue}const pos=extras.get(val)||[];pos.push(j);extras.set(val,pos);if(extras.size>budget){visited.set(id,false);return}};
  const code=members.get(id);if(code===undefined)throw Error("true location missing "+c.id+" "+id);
  let want=c.profiles[code],singles=[...extras].flatMap(([v,arr])=>arr.length===1?[[missing.get(v),arr[0]]]:[]).map(q=>q.join(",")).sort();
  if(key(stats)!==key(want.old)||JSON.stringify(singles)!==JSON.stringify(want.single.map(q=>q.join(",")).sort()))throw Error("bad exact histogram or singleton "+c.id);
  marked.add(code);visited.set(id,true);
 }
 for(const t of c.centers)test(t[3].map(BigInt));for(const a of c.anchors){const center=a.center.map(BigInt),u=a.U.map(p=>p.map(BigInt)),v=a.V.map(p=>p.map(BigInt));for(let i=0;i<k;i++)for(let j=0;j<k;j++)for(let l=0;l<k;l++)test(center.map((p,h)=>p+u[i][h]-u[j][h]+v[i][h]-v[l][h]))}
 if(marked.size!==c.profiles.length)throw Error("unattained listed site "+c.id);
 return {id:c.id,trials,distinct_new_positions:visited.size,admissible:marked.size};
}

function census(c){const T=BigInt(c.betaTrace),C=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(x=>x.map(BigInt)),K=(a,b)=>[a[0]*b[0]+C*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+T*a[1]*b[1]],k=c.lens.length;
const lenkeys=c.lens.map(x=>x.join(",")),ids=new Map(lenkeys.map((x,i)=>[x,i])),P=c.old.concat(c.profiles.map(r=>r.p)).map(v=>v.map(BigInt)),n=P.length,D=P.map(()=>[]);
function length(a,b){let u=P[a].map((x,i)=>x-P[b][i]),v=u.slice(2),l=K(g[0],K(u,u)),s=K(g[1],K(u,v)),r=K(g[2],K(v,v)),q=[m*(l[0]+2n*s[0]+r[0]),m*(l[1]+2n*s[1]+r[1])].join(",");if(!ids.has(q))ids.set(q,ids.size);return ids.get(q)}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=length(i,j);
let core=Array(k).fill(0);for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){if(D[i][j]>=k)throw Error("uncoded base pair");core[D[i][j]]++}
let base=Array(n);for(let i=9;i<n;i++){base[i]=[];for(let j=0;j<9;j++)base[i].push(D[j][i]);}
let active=0,valid=0,hist={},extremal=[],rarest=10,byPalette={},seenLabels={};
for(let a=9;a<n;a++)for(let b=a+1;b<n;b++)for(let e=b+1;e<n;e++)for(let f=e+1;f<n;f++){active++; let rows=[a,b,e,f],cnt=new Map(core.map((x,i)=>[i,x]));let add=(v)=>cnt.set(v,1+(cnt.get(v)||0));
for(let i=0;i<4;i++){for(let x of base[rows[i]])add(x);for(let j=0;j<i;j++)add(D[rows[j]][rows[i]]);if(cnt.size>7)break}
if(cnt.size>7)continue;let C=[...cnt.values()].sort((a,b)=>b-a);if(C.reduce((a,b)=>a+b,0)!==78)throw Error("incomplete");let R=C.filter(v=>v<=13).length;valid++;rarest=Math.min(rarest,R);hist[R]=(hist[R]||0)+1;byPalette[cnt.size]=(byPalette[cnt.size]||0)+1;let key=C.join(",");seenLabels[key]=(seenLabels[key]||0)+1;if(R<=3)extremal.push([a-9,b-9,e-9,f-9,R,C]);}
return {id:c.id,active,valid,hist,byPalette,seenLabels,extremal};}

const here=dirname(fileURLToPath(import.meta.url));
function lines(folder,pat){return readdirSync(folder).filter(s=>pat.test(s)).sort().flatMap(name=>readFileSync(join(folder,name),"utf8").trim().split("\n").map(JSON.parse))}
const old=lines(join(here,"..","nine-anchor-charts"),/^integral-charts-\d\d\.jsonl$/);
const stored=lines(here,/^lower-charts-\d\d\.jsonl$/);
const rows=lines(here,/^per-core-frequencies\.jsonl$/);
const expected=JSON.parse(readFileSync(join(here,"frequencies.json"),"utf8"));
if(stored.length!==470||old.length!==470||rows.length!==470)throw Error("incomplete case inventory");
const sum={n:0,valid:0,models:0,hist:{},byPalette:{},extremalIDs:0,spectra:{}};
let trials=0,positions=0,admissible=0,maximum=0;
for(let i=0;i<470;i++){
  const [c,v]=fullcharts(old[i],makeCandidates,generateCoveredSites);
  if(!same({chart:c,receipt:v},stored[i]))throw Error("chart reconstruction "+c.id);
  if(!same(auditListedSites(c),v))throw Error("coverage replay "+c.id);
  const z=census(c); const {extremal,...row}=z;
  if(!same(row,rows[i]))throw Error("pair histogram "+c.id);
  trials+=v.trials; positions+=v.distinct_new_positions;admissible+=v.admissible;maximum=Math.max(maximum,v.admissible);
  sum.n+=z.active;sum.valid+=z.valid;sum.models+=Number(z.valid>0);sum.extremalIDs+=Number(extremal.length>0);
  for(const [src,dst] of [["hist","hist"],["byPalette","byPalette"],["seenLabels","spectra"]])
    for(const [key,count] of Object.entries(z[src]))sum[dst][key]=(sum[dst][key]||0)+count;
}
sum.extremalDistinctSpectra=Object.keys(sum.spectra).filter(k=>k.split(",").map(Number).filter(t=>t<=13).length===3).length;
sum.freqVectors=Object.keys(sum.spectra).length;
if(!same(sum,expected.quartet_counts))throw Error("whole catalogue does not reproduce");
console.log(JSON.stringify({status:"PASS",models:470,raw_trials:trials,distinct_nonold_positions:positions,admissible_sites:admissible,largest_profile_bank:maximum,quartets:sum.n,seven_or_fewer:sum.valid,rare_frequencies:sum.hist,number_of_labels:sum.byPalette},null,2))
