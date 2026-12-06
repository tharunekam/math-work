/** Strict equality exclusion on the original light cell twelve, using exact integer arithmetic. */
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const pins = {
  "workerCommit": "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c",
  "archiveGitBlob": "d88601a469c3591d38e83d28feb6ae1ecdd9d522",
  "archiveBase64SHA256": "6c02084d22b8e3c4d8045dbf91ac211405e836541d77d9db8cc29cf3b9d6ca22",
  "graphLeanSHA256": "680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b",
  "supportMapSHA256": "aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d",
  "manifestSHA256": "9998c34dc01b5ec1b513ec621b3926f3df26291485a81ff1963c525a853e1b7a",
  "skeletonSHA256": "9e39db0b934ea3cf072d02c8efe1e0783f11a77c525d60a2c3115862bc14bc44"
};
function authenticate(bytes, expected, label) {
  if (sha(bytes) !== expected) throw Error(label + ' failed its bound SHA-256');
  return bytes;
}
function extractTar(data) {
  const members = {};
  for (let offset = 0; offset + 512 <= data.length;) {
    const head = data.subarray(offset, offset + 512);
    const name = head.subarray(0,100).toString('ascii').replace(/\x00.*$/, '');
    if (!name) break;
    const size = parseInt(head.subarray(124,136).toString('ascii').replace(/\x00/g,'').trim(), 8);
    if (!Number.isSafeInteger(size) || size<0 || offset+512+size>data.length) throw Error('invalid tar member');
    offset += 512;
    if (head[156] === 48 || head[156] === 0) {
      if (members[name] !== undefined) throw Error('duplicate member');
      members[name] = data.subarray(offset, offset+size).toString('utf8');
    }
    offset += Math.ceil(size/512)*512;
  }
  return members;
}

function projectC12(members,sha,edges) {
 const manifest=JSON.parse(members['manifest.json']),tree=JSON.parse(members['tree.json']);
 const V=[...Array(13).keys()],same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),must=(v,s)=>{if(!v)throw Error(s)};
 const outer=new Map(tree.nodes.map(n=>[n.id,n])),seen=new Set,leaves=[],blobs={};
 const Mon=V.flatMap(i=>V.filter(j=>j>=i).map(j=>[i,j]));
 const poly=(a,b)=>Mon.map(([i,j])=>BigInt(a[i])*BigInt(b[j])+(i===j?0n:BigInt(a[j])*BigInt(b[i])));
 const edgeSet=new Set(edges.map(([i,j])=>i+','+j)), unit=Mon.map(([i,j])=>i===j?1n:2n);
 const dens=Mon.map(([i,j],h)=>(edgeSet.has(i+','+j)?50n:0n)-4n*unit[h]);
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function leaf(key,rows,z,p,r=0){leaves.push({key,rows,terms:z,policies:p,residualTerms:r})}
 function aff(key,rows,e){const policies=e.policies;
   const scale=policies.reduce((s,p)=>{const d=BigInt(p.denominator)**2n;return s*d/gcd(s,d)},1n);
   let gap=unit.map(()=>0n);for(const p of policies){const d=BigInt(p.denominator),w=BigInt(p.numerator),k=scale/(d*d)*w;
     const q=unit.map(val=>val*d*d);for(const [i,j] of edges){const term=poly(p.coefficients[i],p.coefficients[j]);for(let l=0;l<91;l++)q[l]-=50n*term[l]}for(let l=0;l<91;l++)gap[l]+=k*q[l];}
   const z=[];for(const t of e.nonnegative_terms){const w=BigInt(t.numerator);must(w>=0n,'nonnegative');if(!w)continue;let q;
     if(t.kind==='square'){q=poly(t.linear_coefficients,t.linear_coefficients);z.push(['square',t.linear_coefficients,String(w)])}
     else if(t.kind==='density'){q=dens;z.push(['density',String(w)])}
     else{must(t.kind==='linear_product','affine row type');const [i,j]=t.indices;q=poly(rows[i],rows[j]);z.push([i,j,String(w)])}
     for(let a=0;a<91;a++)gap[a]-=scale*w*q[a]}
   let residualTerms=0;for(let a=0;a<91;a++){must(gap[a]>=0n,'negative coefficient residual');if(gap[a]>0n){z.push([...Mon[a],String(gap[a])+'/'+scale]);residualTerms++}}
   leaf(key,rows,z,policies.length,residualTerms);
 }
 function walkOld(id,rows){must(!seen.has(id),'outer ID');seen.add(id);const n=outer.get(id);
   if(n.kind==='split'){for(const [side,sgn] of [['nonnegative',1],['negative',-1]]){const v=n.coefficients.map(x=>sgn*x);walkOld(n[side],rows.slice(38).some(z=>same(z,v))?rows:[...rows,v])}return}
   const file=manifest.original_leaves[id],raw=members[file.path];must(sha(raw)===file.sha256,'original '+file.path);blobs[file.path]=file.sha256;
   const e=JSON.parse(raw.replace(/"(numerator|denominator)"\s*:\s*(\d{15,})(?=[,}])/g,'"$1":"$2"'));
   if(file.type==='affine'){aff('N'+id,rows,e);return}
   must(same(e.base,[...rows,V.map(()=>1)]),'endpoint base '+id);const ns=e.nodes??{'':e.certificate},visited=new Set;
   function child(path,C){const node=ns[path];must(node&&!visited.has(path),'endpoint tree '+id);visited.add(path);
     if(node.kind==='split'){const v=V.map(j=>2*(node.mask>>j&1)-1);child(path+'0',[...C,v.map(x=>-x)]);child(path+'1',[...C,v]);return}
     must(node.kind==='endpoint_mixture','endpoint leaf kind');for(const t of node.terms){must(BigInt(String(t.at(-1)).split('/')[0])>=0n,'negative certificate weight');if(Number.isInteger(t[0]))must(t[0]>=0&&t[1]<C.length,'row index')}
     leaf('N'+id+'/'+path,C,node.terms,node.policies.length)}
   child('',e.base);must(visited.size===Object.keys(ns).length&&!(e.pending??[]).length,'open endpoint') }
 walkOld(tree.root,tree.root_rows);must(seen.size===outer.size&&Object.keys(blobs).length===24&&leaves.length===333,'whole-cell arity');
 must(leaves.reduce((s,v)=>s+v.policies,0)===4579,'total policies');
 return {leaves,blobs,root:tree.root_rows};
}
function checkOriginalC12(members,leaves,edges) {
 const V=Array.from({length:13},(_,i)=>i), pairs=V.flatMap(i=>V.filter(j=>j>=i).map(j=>[i,j]));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, lcm=(a,b)=>a*b/gcd(a,b);
 const must=(v,s)=>{if(!v)throw Error(s)};
 const fraction=s=>{const [a,b='1']=String(s).split('/');return [BigInt(a),BigInt(b)]};
 const scaleOf=qs=>qs.reduce((d,s)=>lcm(d,fraction(s)[1]),1n);
 const scaled=(s,d)=>{const [a,b]=fraction(s);must(a>=0n&&b>0n&&d%b===0n,'nonnegative rational');return d/b*a};
 function checkDual(rows,terms,wanted){const scale=scaleOf(terms.map(t=>t[1])),out=V.map(()=>0n);
  for(const [i,s] of terms){must(Number.isInteger(i)&&i>=0&&i<rows.length,'dual index');const k=scaled(s,scale);for(const j of V)out[j]+=k*BigInt(rows[i][j])}
  must(V.every(i=>out[i]===scale*BigInt(wanted[i])),'Farkas capacities');}
 const one=pairs.map(([i,j])=>i===j?1n:2n),prod=(a,b)=>pairs.map(([i,j])=>BigInt(a[i])*BigInt(b[j])+(i===j?0n:BigInt(a[j])*BigInt(b[i])));
 let capacities=0,coefficients=0,endpoint=0,affine=0,policies=0,positiveProducts=0,positiveSquares=0,positiveDensity=0;
 const endpointMargin=new Map;const dict=new Map;for(const f of Object.keys(members).filter(x=>x.startsWith('leaves/'))){const n=+(f.split('/')[1].split('-')[0]);dict.set(n,JSON.parse(members[f]));}
 const adj=new Set(edges.map(e=>e.join(','))),density=pairs.map(([i,j],n)=>(adj.has(i+','+j)?50n:0n)-4n*one[n]);
 for(const leaf of leaves){let [,node,path]=/^N(\d+)(?:\/([01]*))?$/.exec(leaf.key);const e=dict.get(+node),rows=leaf.rows;
  for(const t of leaf.terms){const [a]=fraction(t.at(-1));if(a===0n)continue;if(t[0]==='density')positiveDensity++;else if(t[0]==='square')positiveSquares++;else positiveProducts++;}
  if(path===undefined){affine++;for(const p of e.policies){must(p.denominator>0&&p.numerator>0&&V.every(j=>V.reduce((s,i)=>s+2*p.coefficients[i][j],0)===p.denominator),'affine mass');
   for(const i of V){const [a,b]=p.row_capacity_identities[i];checkDual(rows,a,p.coefficients[i]);checkDual(rows,b,V.map(j=>p.denominator*(i===j)-p.coefficients[i][j]));capacities+=2;}policies++}coefficients+=91;continue}
  endpoint++;const n=e.nodes?.[path]??e.certificate,den=scaleOf([...n.policies.map(t=>t[2]),...n.terms.map(t=>t.at(-1))]),left=one.map(()=>0n),right=one.map(()=>0n);let total=0n;
  for(const [m,p,weight,lo,hi] of n.policies){must(m>=0&&m<8192&&p>=0&&p<13&&!(m>>p&1),'endpoint policy');const k=scaled(weight,den);must(k>0n,'strict weight');total+=k;
   const lower=V.map(j=>1-2*(m>>j&1)),upper=V.map(j=>2*((m|1<<p)>>j&1)-1);checkDual(rows,lo,lower);checkDual(rows,hi,upper);capacities+=2;policies++;
   const key=m+','+p;let q=endpointMargin.get(key);if(!q){const win=V.map(i=>i===p?lower:V.map(j=>2*(i===j)*(m>>i&1)));q=one.map(x=>4n*x);
    for(const [i,j] of edges){const ss=prod(win[i],win[j]);for(let h=0;h<91;h++)q[h]-=50n*ss[h]}endpointMargin.set(key,q)}
   for(let j=0;j<91;j++)left[j]+=k*q[j];
  }must(total===den,'unit mixture');
  for(const t of n.terms){const k=scaled(t.at(-1),den),q=t[0]==='square'?prod(t[1],t[1]):t[0]==='density'?density:prod(rows[t[0]],rows[t[1]]);for(let j=0;j<91;j++)right[j]+=4n*k*q[j]}
  must(left.every((z,i)=>z===right[i]),'all 91 exact quadratic coefficients');coefficients+=91;}
 return {endpointLeaves:endpoint,affineLeaves:affine,positivePolicies:policies,capacityIdentities:capacities,quadraticCoefficients:coefficients,positiveProductsIncludingResidual:positiveProducts,positiveSquares,positiveDensity};
}
function analyzeProducts(rows,terms,mask,limit=4000,strictMask=mask){
 const V=rows[0].map((_,i)=>i).filter(i=>mask>>i&1),vec=rows.map(z=>V.map(i=>BigInt(z[i])));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const primitive=v=>{const g=v.reduce(gcd,0n);return g>1n?v.map(x=>x/g):v;};
 let calls=0;
 const pairs=terms.filter(z=>Number.isInteger(z[0])&&Number.isInteger(z[1])&&BigInt(String(z[2]).split('/')[0])>0n).map(z=>z.slice(0,2));
 const sq=terms.filter(z=>z[0]==='square'&&BigInt(String(z[2]).split('/')[0])>0n);
 let eq=new Set;for(const [i,j] of pairs)if(i===j)eq.add(i);for(const z of sq){eq.add(vec.length);vec.push(V.map(i=>BigInt(z[1][i])));}
 function dfs(zero){
  if(++calls>limit)return {open:'budget'};
  const basis=[];
  function reduce(v){let r=v;for(const [p,b] of basis){let k=r[p];if(k!==0n)r=primitive(r.map((q,i)=>q*b[p]-k*b[i]));}return primitive(r);}
  for(const i of zero){let r=reduce(vec[i]);const p=r.findIndex(q=>q!==0n);if(p<0)continue;if(r[p]<0n)r=r.map(q=>-q);
   // Insert pivot before later pivots; earlier basis rows need not be reduced at later columns.
   basis.push([p,r]);basis.sort((a,b)=>a[0]-b[0]);}
  const status=vec.map(v=>{let r=reduce(v);if(r.every(q=>q===0n))return 0;if(r.every(q=>q>=0n)&&r.some((q,k)=>q>0n&&((strictMask>>V[k])&1)))return 1;if(r.every(q=>q<=0n)&&r.some((q,k)=>q<0n&&((strictMask>>V[k])&1)))return -1;return 2;});
  // Every original cone row is nonnegative; every coordinate belonging to T is positive.
  if(status.slice(0,rows.length).includes(-1))return {why:'negative'};
  if(V.some(i=>((strictMask>>i)&1)&&(status[i]===0||status[i]===-1)))return {why:'coordinate'};
  const next=new Set(zero);let amb=null;
  for(const [i,j] of pairs){if(status[i]===0||status[j]===0)continue;
    if(status[i]===1&&status[j]===1)return {why:'positive_product'};
    if(status[i]===1)next.add(j);else if(status[j]===1)next.add(i);else if(!amb)amb=[i,j];}
  if(next.size>zero.size)return dfs(next);
  if(!amb)return {open:'candidate',rank:basis.length,free:V.length-basis.length};
  const a=dfs(new Set([...zero,amb[0]]));if(a.open)return a;
  const b=dfs(new Set([...zero,amb[1]]));if(b.open)return b;return {why:'branch'};
 }
 return {...dfs(eq),calls};
}

function endpointObstruction(basis,V,policy,edges){
 const dim=V.length,free=Array.from({length:dim},(_,j)=>j).filter(j=>!basis.some(([i])=>i===j));if(free.length>2||free.length===0)return null;
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const modes=free.map(k=>{const x=Array(dim).fill(0n);x[k]=1n;
  for(let t=basis.length-1;t>=0;t--){const [i,r]=basis[t];let z=0n;for(let j=i+1;j<dim;j++)z+=r[j]*x[j];let g=gcd(z,r[i]);let f=r[i]/g;for(let j=0;j<dim;j++)x[j]*=f;x[i]=-z/g;}
  return [...Array(13)].map((_,i)=>V.includes(i)?x[V.indexOf(i)]:0n)});
 const add=(u,v)=>u.map((s,i)=>s+v[i]);const vals=(n,m,j)=>{let all=n.reduce((a,b)=>a+b,0n),w=n.map((b,i)=>(m>>i&1)?2n*b:0n);w[j]=all-w.reduce((a,b)=>a+b,0n);return 4n*all*all-50n*edges.reduce((a,[i,j])=>a+w[i]*w[j],0n)};
 let vec=[];for(const [m,j] of policy){let a=vals(modes[0],m,j);if(free.length===1){if(a)return 'quadratic-rank-one';continue}
  let b=vals(modes[1],m,j),cross=vals(add(...modes),m,j)-a-b;vec.push([a,cross,b]);}
 if(free.length===2){let pivots=[];for(let v of vec){for(const [i,h] of pivots){const z=v[i];if(z!==0n)v=v.map((e,j)=>e*h[i]-h[j]*z)}
   const i=v.findIndex(e=>e!==0n);if(i<0)continue;const common=v.reduce(gcd,0n);v=v.map(z=>z/common);pivots.push([i,v]);pivots.sort((a,b)=>a[0]-b[0])}
  if(pivots.length===3)return 'quadratic-rank-three';
  if(pivots.length===2){const p=pivots[0][1],q=pivots[1][1],X=p[1]*q[2]-p[2]*q[1],Y=p[2]*q[0]-p[0]*q[2],Z=p[0]*q[1]-p[1]*q[0];if(Y*Y!==X*Z)return 'quadratic-Veronese';const ray=X!==0n?modes[0].map((t,h)=>X*t+Y*modes[1][h]):modes[1];if(ray.reduce((a,b)=>a+b,0n)===0n||ray.some(t=>t>0n)&&ray.some(t=>t<0n))return 'quadratic-mass-or-sign';}
 }return null;}
function analyzeEquality(rows,terms,mask,limit=4000,strictMask=mask,policy=[],edges=[]){
 const V=rows[0].map((_,i)=>i).filter(i=>mask>>i&1),vec=rows.map(z=>V.map(i=>BigInt(z[i])));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const primitive=v=>{const g=v.reduce(gcd,0n);return g>1n?v.map(x=>x/g):v;};
 let calls=0;
 const pairs=terms.filter(z=>Number.isInteger(z[0])&&Number.isInteger(z[1])&&BigInt(String(z[2]).split('/')[0])>0n).map(z=>z.slice(0,2));
 const sq=terms.filter(z=>z[0]==='square'&&BigInt(String(z[2]).split('/')[0])>0n);
 let eq=new Set;for(const [i,j] of pairs)if(i===j)eq.add(i);for(const z of sq){eq.add(vec.length);vec.push(V.map(i=>BigInt(z[1][i])));}
 function dfs(zero){
  if(++calls>limit)return {open:'budget'};
  const basis=[];
  function reduce(v){let r=v;for(const [p,b] of basis){let k=r[p];if(k!==0n)r=primitive(r.map((q,i)=>q*b[p]-k*b[i]));}return primitive(r);}
  for(const i of zero){let r=reduce(vec[i]);const p=r.findIndex(q=>q!==0n);if(p<0)continue;if(r[p]<0n)r=r.map(q=>-q);
   // Insert pivot before later pivots; earlier basis rows need not be reduced at later columns.
   basis.push([p,r]);basis.sort((a,b)=>a[0]-b[0]);}
  const status=vec.map(v=>{let r=reduce(v);if(r.every(q=>q===0n))return 0;if(r.every(q=>q>=0n)&&r.some((q,k)=>q>0n&&((strictMask>>V[k])&1)))return 1;if(r.every(q=>q<=0n)&&r.some((q,k)=>q<0n&&((strictMask>>V[k])&1)))return -1;return 2;});
  // Every original cone row is nonnegative; every coordinate belonging to T is positive.
  if(status.slice(0,rows.length).includes(-1))return {why:'negative'};
  if(V.some(i=>((strictMask>>i)&1)&&(status[i]===0||status[i]===-1)))return {why:'coordinate'};
  const next=new Set(zero);let amb=null;
  for(const [i,j] of pairs){if(status[i]===0||status[j]===0)continue;
    if(status[i]===1&&status[j]===1)return {why:'positive_product'};
    if(status[i]===1)next.add(j);else if(status[j]===1)next.add(i);else if(!amb)amb=[i,j];}
  if(next.size>zero.size)return dfs(next);
  if(!amb){const obstruction=endpointObstruction(basis,V,policy,edges);if(obstruction)return {why:obstruction};return {open:'candidate',rank:basis.length,free:V.length-basis.length}};
  const a=dfs(new Set([...zero,amb[0]]));if(a.open)return a;
  const b=dfs(new Set([...zero,amb[1]]));if(b.open)return b;return {why:'branch'};
 }
 return {...dfs(eq),calls};
}

function auditCell(members,graph,rootHashes,supports,sha){
 const V=Array.from({length:13},(_,i)=>i),edge=(i,j)=>Boolean(graph[i]>>j&1),edges=V.flatMap(i=>V.filter(j=>j>i&&edge(i,j)).map(j=>[i,j]));
 const indep=Array.from({length:8192},(_,m)=>m).filter(m=>edges.every(([i,j])=>!((m>>i&1)&&(m>>j&1))));
 const max=indep.filter(m=>!indep.some(n=>m!==n&&(m&n)===m));
 const physical=V.map(i=>V.map(j=>Number(i===j)));
 for(const m of max)physical.push(V.map(j=>2-5*(m>>j&1)));
 for(const [p,q] of [[5,6],[5,8],[8,9]])physical.push(V.map(j=>Number(j===p)-Number(j===q)));
 physical.push(V.map(j=>j<5?-1:1));const extras=[];let bit=0;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(!edge(i,j)){const low=V.map(z=>11-50*Number(z===i||z===j));
   if(12>>(4-bit)&1){physical.push(V.map(z=>1-2*Number(z===i||z===j||z>=5&&!edge(i,z)&&!edge(j,z))));extras.push(low.map(x=>-x))}
   else physical.push(low);bit++}
 physical.push(...extras);
 const projects=projectC12(members,sha,edges);
 if(JSON.stringify(physical)!==JSON.stringify(projects.root))throw Error('original light C12 root differs');
 const numeric=checkOriginalC12(members,projects.leaves,edges);
 const cores=supports.filter(i=>i.toString(2).replaceAll('0','').length===9);
 const all=Array.from({length:8192},(_,m)=>m).filter(m=>cores.some(k=>(m&k)===k));
 if(cores.length!==19||all.length!==120||JSON.stringify(all)!==JSON.stringify(supports))throw Error('support closure');
 let broad=0,extra=0,bt=0,xt=0;const exceptions=[],reason={};
 for(const leaf of projects.leaves){const match=/^N(\d+)(?:\/([01]*))?$/.exec(leaf.key);
  for(const core of cores){const first=analyzeProducts(leaf.rows,leaf.terms,8191,1800,core);bt+=first.calls;
   if(!first.open){broad++;reason[first.why]=(reason[first.why]??0)+1;continue}
   if(match[2]===undefined)throw Error('unresolved affine singleton '+leaf.key);
   const src=JSON.parse(members['leaves/'+match[1]+'-endpoint_tree.json']);const policy=(src.nodes?.[match[2]]??src.certificate).policies;
   const last=analyzeEquality(leaf.rows,leaf.terms,8191,50000,core,policy,edges);xt+=last.calls;
   if(last.open)throw Error('unresolved compulsory 9-core '+core+' at '+leaf.key);
   exceptions.push({leaf:leaf.key,core,productOnly:first.open,completed:last.why,calls:last.calls});extra++;
  }}
 return {source:rootHashes,cell:12,originalHybridRegions:Object.keys(projects.blobs).length,originalMemberSHA256:projects.blobs,rootRows:physical.length,
  ...numeric,positiveAffineResidualMonomials:projects.leaves.reduce((s,k)=>s+k.residualTerms,0),leaves:projects.leaves.length,
  residualSupports:all.length,minimalCores:cores,leafCorePairs:broad+extra,productAndSquareExclusions:broad,individualEnergyExclusions:extra,
  unresolved:0,productOnlyEliminationCalls:bt,additionalCompleteEliminationCalls:xt,productOnlyReasons:reason,individualEnergyBranches:exceptions};
}

const base64=authenticate(read('../../search/cell12-w22-hybrid-complete.tar.xz.b64'),pins.archiveBase64SHA256,'original C12 archive');
const decoder=authenticate(read('decode-original-xz.js'),'141fde4e6dc36e8cdf05b64367288d9979a1d4dd769490fa0bdc9d4370cff1bb','registered XZ decoder');
const chunks=[];
Function('return ('+decoder+')')()(new Uint8Array(Buffer.from(base64,'base64')),chunk=>chunks.push(Buffer.from(chunk)));
const members=extractTar(Buffer.concat(chunks));
authenticate(members['manifest.json'],pins.manifestSHA256,'24 original regions');
authenticate(members['tree.json'],pins.skeletonSHA256,'original signed C12 skeleton');
const guard=authenticate(read('../c00-sharpness/C00PrimitiveGuard.lean'),pins.graphLeanSHA256,'verified original graph');
const originalGraph=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((x,i)=>{if(+x[1]!==i)throw Error('original row order');return +x[2]});
const supports=JSON.parse(authenticate(read('../vega-uniform/cycle-envelope/five-cycle-homomorphisms/six-positive-templates.json'),pins.supportMapSHA256,'residual supports')).maps.map(row=>row.support);
const receipt=auditCell(members,originalGraph,pins,supports,sha);
console.log(JSON.stringify(receipt,null,2));
