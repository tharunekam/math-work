import assert from 'node:assert/strict';

const noncyclic = [[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[3,7,9],[2,3,11],[3,6,8],[3,10,12],[2,4,6],[2,5,7],[2,8,10],[2,9,12],[1,6,9],[6,7,12],[6,10,11],[4,5,10],[1,7,10],[4,7,11],[4,8,9],[1,4,12],[1,8,11],[5,8,12],[5,9,11]];

function templates(){const cyc=[];for(let i=0;i<13;i++)for(const base of [[0,1,4],[0,2,7]])cyc.push(base.map(j=>(i+j)%13));return [noncyclic,cyc].map(rows=>{const t=Array.from({length:13},(_,i)=>Array.from({length:13},(_,j)=>i===j?i:-1));for(const [a,b,c]of rows)for(const[x,y,z]of[[a,b,c],[a,c,b],[b,c,a]])t[x][y]=t[y][x]=z;if(t.flat().some(j=>j<0))throw Error();const seed=[0,1,Array.from({length:13},(_,i)=>i).find(i=>i!==0&&i!==1&&i!==t[0][1])],q=seed.slice(),arr=[];for(let j=0;j<q.length;j++)for(let i=0;i<j;i++){const z=t[q[i]][q[j]];if(!q.includes(z)){arr.push([i,j]);q.push(z);}}
const aut=[];for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(a!==b)for(let c=0;c<13;c++)if(![a,b,t[a][b]].includes(c)){const f=[a,b,c],m=Array(13);for(const[i,j]of arr)f.push(t[f[i]][f[j]]);if(new Set(f).size!==13)continue;for(let i=0;i<13;i++)m[q[i]]=f[i];if(rows.every(([u,v,w])=>t[m[u]][m[v]]===m[w]))aut.push(m);}const roots=[];for(let i=0;i<13;i++)if(!roots.some(j=>aut.some(m=>m[j]===i)))roots.push(i);return {rows,t,aut,roots};});}

function doubleLayerMasks(k){const sets=(n,b)=>Array.from({length:1<<n},(_,i)=>i).filter(i=>i.toString(2).split('1').length===b+1),pop=x=>{let s=0;while(x){s++;x&=x-1;}return s;},shift=(s,d)=>((s<<d)|(s>>(11-d)))&2047,trip=sets(11,3),types=[];const seen=new Set;for(const t of trip){if(seen.has(t))continue;const signs=[];for(let d=1;d<=5;d++)if(pop(t&shift(t,d))>1)signs.push(d);if(signs.length)continue;const orb=new Set(Array.from({length:11},(_,d)=>shift(t,d)));for(let q of orb)seen.add(q);types.push([...orb]);}let stats={signed:0,overlap:0,support:0,withPure:0},examples=[];for(let lp=Math.max(0,k-4);lp<=Math.min(4,k);lp++)for(const L of sets(11,lp))for(const R of sets(11,k-lp)){if(L&R)continue;stats.signed++;const U=L|R,ints=Array.from({length:5},(_,j)=>(L&shift(L,j+1))|(R&shift(R,j+1)));if(ints.some(f=>pop(f)>3))continue;stats.overlap++;
 for(const T of [[],...types]){const pure=T.filter(q=>(q&U)===q);if(pure.some(q=>(q&L)===q||(q&R)===q))continue;let ok=true;for(let d=1;d<=5;d++){const F=ints[d-1],l=pop(F);if(l===3&&!pure.includes(F)){ok=false;break;}for(const q of pure){if(pop(q&F)>=2&&(q&F)!==q){ok=false;break;}const p=shift(q,d);if(pop(p&F)>=2&&(p&F)!==p){ok=false;break;}}if(!ok)break;}if(ok){stats.support++;if(pure.length)stats.withPure++;examples.push({L,R,base:T[0]??null,pure});}}}return{stats,examples};}

function forcedBlocks(S,lines,G,additional=[]){const N=66,idx=(i,j)=>Math.min(i,j)*66+Math.max(i,j),par=Array.from({length:4356},(_,i)=>i);let count=0;
function find(i){while(par[i]!==i){par[i]=par[par[i]];i=par[i];}return i;}function union(a,b){a=find(a);b=find(b);if(a!==b){par[b]=a;count++;}}
const supports=G.map(g=>new Set(S.map(x=>g[x])));for(const g of G)for(const l of lines){const[a,b,c]=l.map(x=>g[x]);union(idx(a,b),idx(a,c));union(idx(a,b),idx(b,c));}
for(const b of additional)for(let i=0;i<b.length;i++)for(let j=0;j<i;j++)union(idx(b[0],b[1]),idx(b[i],b[j]));
for(let step=0;;step++){const prev=count,C=new Map;for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){const k=find(idx(i,j));if(!C.has(k))C.set(k,new Set);const s=C.get(k);s.add(i);s.add(j);}
const hist={};for(const[k,s]of C){const a=[...s];hist[a.length]=(hist[a.length]||0)+1;if(a.length>6||supports.some(h=>a.filter(x=>h.has(x)).length>3))return{bad:true,step,sample:a,reason:a.length>6?'size':'intersection'};for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)union(k,idx(a[i],a[j]));}
if(count===prev)return{bad:false,step,hist,blocks:[...C.values()].map(s=>[...s].sort((a,b)=>a-b)).filter(b=>b.length>2)};}}

function testPhysical7(t,embedding,dir,ray){const N=133,G=(x,k)=>x?1+11*Math.floor((x-1)/11)+(x-1+k)%11:0,known=embedding.labels,external=Array.from({length:13},(_,i)=>i).filter(x=>!known.includes(x)),ans=[];for(let mask=0;mask<64;mask++){const P=Array(13);for(let j=0;j<7;j++){const i=known[j],sg=Math.floor(embedding.phys[j]/11);P[i]=1+11*sg+ray[i];}for(let j=0;j<6;j++){const i=external[j];P[i]=1+22*dir[i]+11*(mask>>j&1)+ray[i];}
 const mark=new Int16Array(N*N).fill(-1),lines=[],sets=Array.from({length:11},(_,d)=>P.map(x=>G(x,d))),B=sets.map(q=>new Set(q)),rootbits=new Int16Array(N),indices=Array.from({length:13},(_,i)=>i);for(let k=0;k<11;k++)for(let x of sets[k])rootbits[x]|=1<<k;let ok=true;
 function add(a,b,c){for(const[x,y,z]of[[a,b,c],[b,c,a],[c,a,b]]){if(mark[N*x+y]>=0&&mark[N*x+y]!==z)return false;mark[N*x+y]=mark[N*y+x]=z;}return true;}
 for(let i=0;i<6;i++){const L=[0,1+22*i,12+22*i];lines.push(L);for(let k=0;k<11;k++)add(...L.map(x=>G(x,k)));}
 for(let i=0;i<13&&ok;i++)for(let j=0;j<i&&ok;j++){let k=t[i][j];if(k<=i)continue;const L=[P[i],P[j],P[k]];if(L.every(x=>Math.floor((x-1)/11)===Math.floor((L[0]-1)/11))) {ok=false;break;}lines.push(L);for(let d=0;d<11;d++)if(!add(...L.map(x=>G(x,d)))){ok=false;break;}}if(!ok)continue;
 for(let d=1;d<=5;d++){const H=P.filter(x=>B[d].has(x));if(H.length>3||H.length===3&&mark[N*H[0]+H[1]]!==H[2])ok=false;}if(!ok)continue;
 const Q=new Uint8Array(15),visit=new Uint32Array(N);let stamp=0;
 outer:for(const[a,b,c]of lines)for(let x=0;x<N;x++)if(x!==a&&x!==b&&x!==c){stamp++;let n=3;Q[0]=a;Q[1]=b;Q[2]=x;visit[a]=visit[b]=visit[x]=stamp;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const z=mark[N*Q[i]+Q[j]];if(z<0||visit[z]===stamp)continue;Q[n++]=z;visit[z]=stamp;if(n>13){ok=false;break outer;}for(let bs=rootbits[z];bs;bs&=bs-1){const k=31-Math.clz32(bs&-bs),H=[];for(let l=0;l<n;l++)if(rootbits[Q[l]]>>k&1)H.push(Q[l]);if(H.length<n&&(H.length>=4||H.length===3&&mark[N*H[0]+H[1]]!==H[2])){ok=false;break outer;}}}}
 if(ok)ans.push(mask);}return ans;}

function layerFits(spec,table,embedding,firstOnly=true,cap=50000){const U=spec.L|spec.R,m=spec.base,maskPoints=Q=>Array.from({length:11},(_,i)=>i).filter(i=>Q>>i&1),base=maskPoints(m),dset=new Set;for(let i=0;i<3;i++)for(let j=0;j<i;j++){const d=Math.abs(base[i]-base[j]);dset.add(Math.min(d,11-d));}const shapes=[base,...[1,2,3,4,5].filter(v=>!dset.has(v)).map(v=>[0,v])],slots=shapes.map(r=>6-r.length),ray=new Int8Array(13).fill(-1),known=embedding.labels,phys=embedding.phys;for(let i=0;i<7;i++)ray[known[i]]=phys[i]%11;
const need=Array.from({length:13},()=>[]);for(let i=0;i<7;i++)for(let j=0;j<i;j++){const c=table[known[i]][known[j]];if(ray[c]>=0)continue;const a=phys[i]%11,b=phys[j]%11;let match=0;for(let l=0;l<3;l++)for(let d=0;d<11;d++)if(shapes[l].includes((a-d+11)%11)&&shapes[l].includes((b-d+11)%11)){need[c].push([l,d]);match++;}if(match!==1)throw Error('pair index');}
const external=Array.from({length:13},(_,i)=>i).filter(i=>ray[i]<0),{src,off}=embedding.coord,parts=[];for(const e of external){const last=parts.find(r=>src[r[0]]===src[e]);if(last)last.push(e);else parts.push([e]);}parts.sort((a,b)=>b.reduce((s,e)=>s+need[e].length,0)-a.reduce((s,e)=>s+need[e].length,0));const dirs=new Int8Array(13).fill(-1);for(const e of known)dirs[e]=0;
function edge(a,b){let l=Math.floor(a/11),r=Math.floor(b/11),x=a%11,y=b%11;if(l>r){[l,r]=[r,l];[x,y]=[y,x];}let d=(y-x+11)%11;if(l===r)d=Math.min(d,11-d);return l+6*r+36*d;}
let valid=0,nodes=0,one=null,placements=0,passedForced=0,branchCut=0;function go(depth,groups){if(firstOnly&&one||nodes>=cap)return;nodes++;if(depth===parts.length){placements++;const S=Array.from(ray,(v,i)=>11*dirs[i]+v),all=[];for(let i=0;i<13;i++)for(let j=0;j<i;j++){const z=table[i][j];if(z>i)all.push([S[i],S[j],S[z]]);}const B=shapes.map(row=>new Set(row));for(const e of external)for(const [b,d]of need[e])B[b].add(11*dirs[e]+(ray[e]-d+11)%11);const additional=B.flatMap(z=>G11.map(g=>[...z].map(i=>g[i])));const F=forcedBlocks(S,all,G11,additional);if(F.bad)return;passedForced++;const signs=testPhysical7(table,embedding,dirs,ray);if(signs.length){valid++;if(!one)one={rays:[...ray],dirs:[...dirs],S,all,hist:F.hist,signs};}return;}const part=parts[depth],k=part[0];for(let l=1;l<=Math.min(groups+1,5);l++)for(let x=0;x<(l===groups+1?1:11);x++){let ok=true;for(let e of part){const y=(x+off[e]-off[k]+11)%11;if(external.some(j=>dirs[j]===l&&ray[j]===y)){ok=false;break;}dirs[e]=l;ray[e]=y;}
 if(ok){const B=shapes.map(row=>new Set(row));for(const e of external)if(dirs[e]>0)for(const [b,d]of need[e])B[b].add(11*dirs[e]+(ray[e]-d+11)%11);const E=new Set;if(B.some(s=>s.size>6))ok=false;if(ok)for(const s of B){const a=[...s];for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){const e=edge(a[i],a[j]);if(E.has(e)){ok=false;break;}E.add(e);}}}
 if(ok)go(depth+1,Math.max(groups,l));for(let e of part){ray[e]=-1;dirs[e]=-1;}if(firstOnly&&one||nodes>=cap)return;}}
go(0,0);return{one,valid,nodes,placements,passedForced,branchCut,cut:nodes>=cap};}

function d7Embed(spec,t,early=false){const U=spec.L|spec.R,raw=Array.from({length:11},(_,i)=>i).filter(x=>U>>x&1),maskTriple=(a,b,c)=>(1<<a)|(1<<b)|(1<<c),col=new Set(spec.pure),line=raw.filter(x=>spec.pure[0]>>x&1),order=[...line,...raw.filter(x=>!line.includes(x))],phys=order.map(x=>x+(spec.L>>x&1?0:11)),n=order.length,tests=Array.from({length:n},()=>[]);for(let k=3;k<n;k++)for(let j=0;j<k;j++)for(let i=0;i<j;i++)tests[k].push([i,j,col.has(maskTriple(order[i],order[j],order[k]))]);const seed=[],seen=new Set;for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(a!==b&&!seen.has(13*a+b)){seed.push([a,b,t.t[a][b]]);for(const g of t.aut)seen.add(13*g[a]+g[b]);}let examined=0,admitted=0,physical=0,fitNodes=0,cut=0,placements=0,passedForced=0,branchCut=0,one=null;
 const f=[];function go(k,mask){if(k===n){examined++;const res={src:Array.from({length:13},(_,i)=>i),off:Array(13).fill(0)};if(res){physical++;const emb={labels:[...f],phys,coord:res},q=fitLayer(spec,t.t,emb,true,500000);fitNodes+=q.nodes;placements+=q.placements;passedForced+=q.passedForced;branchCut+=q.branchCut;if(q.cut)cut++;if(q.one){admitted++;if(!one)one={...emb,partial:q.one};}}return;}for(let v=0;v<13;v++)if(!(mask>>v&1)&&tests[k].every(([i,j,yes])=>(t.t[f[i]][f[j]]===v)===yes)){f[k]=v;go(k+1,mask|1<<v);if(early&&admitted)return;}}
 for(const [a,b,c]of seed){f[0]=a;f[1]=b;f[2]=c;go(3,(1<<a)|(1<<b)|(1<<c));if(early&&admitted)break;}return{examined,physical,fitNodes,cut,placements,passedForced,branchCut,admitted,one};}

const G11=Array.from({length:11},(_,d)=>Array.from({length:66},(_,x)=>11*Math.floor(x/11)+(x+d)%11));
const fourAndThree=doubleLayerMasks(7);
function affine(s,a,b){let out=0;for(let i=0;i<11;i++)if(s>>i&1)out|=1<<((a*i+b)%11);return out;}
const covered=new Set(),C=[];
for(const model of fourAndThree.examples){
 if(!model.pure.length)continue;
 const key=model.L+2048*model.R+4194304*model.base;
 if(covered.has(key))continue;
 C.push(model);
 for(let a=1;a<11;a++)for(let b=0;b<11;b++){
  const x=affine(model.L,a,b),y=affine(model.R,a,b);
  const z=Math.min(...Array.from({length:11},(_,d)=>affine(model.base,a,d)));
  covered.add(x+2048*y+4194304*z);covered.add(y+2048*x+4194304*z);
 }
}
assert.equal(C.length,17);assert.equal(covered.size,3740);
const T=templates(), total={examined:0,fitNodes:0,placements:0,passedForced:0,admitted:0,cut:0};
assert.deepEqual(T.map(k=>k.aut.length),[6,39]);
for(const [k,spec]of C.entries())for(let ty=0;ty<2;ty++){
 const q=d7Embed(spec,T[ty],false);
 for(const name of Object.keys(total))total[name]+=q[name];
 console.log(JSON.stringify([k,ty,q.examined,q.fitNodes,q.placements,q.passedForced,q.admitted,q.cut]));
}
assert.deepEqual(total,{examined:10730,fitNodes:128229,placements:61426,passedForced:375,admitted:0,cut:0});
console.log(JSON.stringify(total));

