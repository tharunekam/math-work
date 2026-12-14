function experiment(){
const H=[[0,0],[1,0],[-1,0],[0,1],[0,-1],[1,1],[-1,-1]],N=([x,y])=>x*x-x*y+y*y,M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],C=([a,b])=>[a-b,-b],A=([a,b],[c,d])=>[a+c,b+d],cmp=(a,b)=>a[0]-b[0]||a[1]-b[1],sort=(a,b)=>N(a)-N(b)||cmp(a,b);
function res(x,g){const q=N(g);return M(x,C(g)).map(v=>(v%q+q)%q)}
function reps(g){const q=N(g),m=Math.abs(g[0])+Math.abs(g[1])+2,out=[];for(let a=-m;a<=m;a++)for(let b=-m;b<=m;b++)if(M([a,b],C(g)).every(v=>-q<=2*v&&2*v<q))out.push([a,b]);if(out.length!==q)throw Error("reps");return out}
function seed(g){const q=N(g);if(q===7)return H.slice().sort(cmp);const rows=new Map(),h=C(g);
for(const a of reps(g))for(const b of reps(h)){const x=A(a,b),u=res(x,g).join(","),v=res(x,h).join(",");if(!rows.has(u))rows.set(u,new Map());const row=rows.get(u);if(!row.has(v)||sort(x,row.get(v))<0)row.set(v,x)}
const parse=s=>s.split(",").map(Number),mt=new Map(),adj=new Map([...rows].map(([u,r])=>[u,[...r].sort(([v,x],[w,y])=>sort(x,y)||cmp(parse(v),parse(w)))]));
function aug(u,seen){for(const [v,x] of adj.get(u)){if(seen.has(v))continue;seen.add(v);if(!mt.has(v)||aug(mt.get(v)[0],seen)){mt.set(v,[u,x]);return true}}return false}
for(const u of [...rows.keys()].sort((a,b)=>cmp(parse(a),parse(b))))if(!aug(u,new Set()))throw Error("matching");
const t=[...mt.values()].map(x=>x[1]).sort(cmp);if(t.length!==q||new Set(t.map(x=>res(x,g).join(","))).size!==q||new Set(t.map(x=>res(x,h).join(","))).size!==q)throw Error("seed");return t}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function hash(vals){let h=14695981039346656037n;for(const v of [...vals].sort((a,b)=>a-b))for(const c of `${v}\n`)h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")}
function build(gs){const qs=gs.map(N),P=qs.reduce((a,b)=>a*b,1),seeds=gs.map(seed),weights=gs.map((_,j)=>gs.reduce((w,g,i)=>i===j?w:M(w,i<j?g:C(g)),[1,0]));
let cloud=[[0,0,0]];
for(let j=0;j<gs.length;j++){const terms=seeds[j].map((x,k)=>{const [a,b]=M(weights[j],x);return [2*a-b,b,k%2]});cloud=cloud.flatMap(([x,y,c])=>terms.map(([a,b,k])=>[x+a,y+b,c^k]))}
if(new Set(cloud.map(([x,y])=>`${x},${y}`)).size!==P)throw Error("duplicate");
const maxradius2=Math.max(...cloud.map(([x,y])=>(x*x+3*y*y)/4));let l=cloud.filter(x=>!x[2]),r=cloud.filter(x=>x[2]);l.pop();if(l.length!==r.length)throw Error("unbalanced");
const labels=new Set();for(const [x,y] of l)for(const [a,b] of r)labels.add(((x-a)**2+3*(y-b)**2)/4);
return {gs,qs,n:l.length,K:labels.size,gcd:[...labels].reduce(gcd,0),maxradius2,edges:l.length*r.length,hash:hash(labels),seeds,weights}}
return [[[3,1],[4,1]],[[3,1],[5,2]],[[3,1],[6,1]],[[3,1],[4,1],[5,2]],[[3,1],[4,1],[6,1]],[[3,1],M([4,1],[5,2])]].map(build)}
console.log(JSON.stringify(experiment()));
