import { readFileSync, writeFileSync } from 'node:fs';
const file=name=>new URL(name,import.meta.url);
const declared=[594,165,330,660,297,1042,1029,1034,1044,1033,992],extras=[417,834,676,360,720];
const masks=[...declared,...extras], vertices=Array.from({length:16},(_,i)=>i);
const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c;}, first=x=>31-Math.clz32(x&-x);
const maximal=Array.from({length:2048},(_,m)=>m).filter(m=>declared.every((r,v)=>m>>v&1?!(m&r):!!(m&r)));
if(maximal.length!==16||masks.some(m=>!maximal.includes(m)))throw Error('incorrect signatures');
const H=masks.map(m=>masks.reduce((a,n,v)=>a|(+!(m&n)<<v),0));
function vega(d){const c=3*d-1,n=c+8,A=Array(n).fill(0);function add(i,j){A[i]|=1<<j;A[j]|=1<<i;}
 for(let i=0;i<c;i++){for(let j=i+1;j<c;j++)if(j-i>=d&&j-i<=2*d-1)add(i,j);const g=Math.floor(i/d);add(i,c+g);add(i,c+g+3);}
 for(let k=0;k<6;k++){add(c+k,c+(k+1)%6);add(c+k,c+6+k%2);}add(c+6,c+7);return A;}
function andras(d){const n=3*d-1;return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>j).reduce((m,j)=>m|(+ (Math.abs(i-j)>=d&&Math.abs(i-j)<2*d)<<j),0));}
const A13=vega(2),A16=vega(3),F4=andras(4);
function verifyMap(source,mask,B,map){if(map.length!==source.length)throw Error('map length');
 for(const i of vertices){if(!(mask>>i&1)){if(map[i]!==-1)throw Error('outside');continue;}
 if(!Number.isInteger(map[i])||map[i]<0||map[i]>=B.length)throw Error('target');
 for(const j of vertices)if((mask>>j&1)&&(source[i]>>j&1)&&!(B[map[i]]>>map[j]&1))throw Error('edge image');}}
function hom(A,mask,B){const n=A.length,m=B.length,U=vertices.filter(i=>mask>>i&1),start=Array(n).fill(0);for(const i of U)start[i]=(1<<m)-1;
 function extend(D){let mod=true;while(mod){mod=false;for(const i of U){let keep=D[i];for(let opts=D[i];opts;opts&=opts-1){const b=first(opts);
 for(let nei=A[i]&mask;nei;nei&=nei-1)if(!(B[b]&D[first(nei)])){keep&=~(1<<b);break;}}
 if(!keep)return null;if(keep!==D[i]){D[i]=keep;mod=true;}}}
 let sel=-1,k=m+1,deg=-1;for(const i of U){const count=pc(D[i]),di=pc(A[i]&mask);if(count>1&&(count<k||count===k&&di>deg)){sel=i;k=count;deg=di;}}
 if(sel<0)return D.map(q=>q?first(q):-1);for(let opts=D[sel];opts;opts&=opts-1){const d=D.slice();d[sel]=opts&-opts;const ans=extend(d);if(ans)return ans;}return null;}
 const r=extend(start);if(r)verifyMap(A,mask,B,r);return r;}
function canonical(mask,adj){const vs=vertices.filter(i=>(mask>>i)&1),n=vs.length,nei=vs.map(i=>vs.map((j,k)=>(adj[i]>>j&1)?k:-1).filter(k=>k>=0));
 function refine(colors){for(;;){const keys=nei.map((ls,i)=>[colors[i],...ls.map(j=>colors[j]).sort((a,b)=>a-b)].join(',')),names=[...new Set(keys)].sort(),fresh=keys.map(s=>names.indexOf(s));if(names.length===new Set(colors).size)return fresh;colors=fresh;}}
 function search(colors){colors=refine(colors);const cells=new Map;for(let v=0;v<n;v++){const c=colors[v];if(!cells.has(c))cells.set(c,[]);cells.get(c).push(v);}
 const rem=[...cells].filter(([,a])=>a.length>1).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);if(!rem.length){const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>colors[a]-colors[b]);let w='';for(let i=0;i<n;i++)for(let j=0;j<i;j++)w+=(adj[vs[order[i]]]>>vs[order[j]])&1;return w;}
 let least;for(const v of rem[0][1]){const cc=colors.slice();cc[v]=n+1;const w=search(cc);if(least===undefined||w<least)least=w;}return least;}
 return search(nei.map(x=>x.length));}
function cyclicColor(mask){const U=vertices.filter(i=>mask>>i&1).sort((a,b)=>pc(H[b]&mask)-pc(H[a]&mask)||a-b),col=Array(16).fill(-1);let complete=0,acyclic=0;
 function dag(){const ind=Array(16).fill(0),out=H.map(()=>[]);for(const i of U)for(const j of U)if((H[i]>>j&1)&&col[j]===(col[i]+1)%3){ind[j]++;out[i].push(j);}
 const todo=U.filter(i=>!ind[i]);let count=0;while(todo.length){const i=todo.pop();count++;for(const j of out[i])if(!--ind[j])todo.push(j);}return count===U.length;}
 function go(k){if(k===U.length){complete++;if(dag())acyclic++;return;}const i=U[k];for(let c=0;c<(k?3:1);c++)if(U.every(j=>col[j]!==c||!(H[i]>>j&1))){col[i]=c;go(k+1);col[i]=-1;}}
 go(0);return {mask,complete,acyclic};}
const largeFirst=Array.from({length:65536},(_,m)=>m).sort((a,b)=>pc(b)-pc(a)||a-b);
function known(positive,m){return positive.some(x=>(m&x.mask)===m);}
function compute(){const positive13=[],positive4=[],neg13=[],remaining=[];
 for(const m of largeFirst){if(known(positive13,m))continue;const f=hom(H,m,A13);if(f)positive13.push({mask:m,map:f});else neg13.push(m);}
 for(const m of neg13){if(known(positive4,m))continue;const f=hom(H,m,F4);if(f)positive4.push({mask:m,map:f});else remaining.push(m);}
 function minimal(ms){const set=new Set(ms);return ms.filter(m=>vertices.every(i=>!(m>>i&1)||!set.has(m^(1<<i)))).sort((a,b)=>a-b);}
 const census=Array.from({length:17},()=>[0,0,0]);for(const m of largeFirst)census[pc(m)][known(positive13,m)?0:known(positive4,m)?1:2]++;
 const min13=minimal(neg13),breaks=minimal(remaining),colors=breaks.map(cyclicColor);if(colors.some(x=>x.acyclic))throw Error('Target larger than F4 may be possible');
 const old=JSON.parse(readFileSync(file('vega16-andrasfai-additional-certificate.json'))),oldWords=new Map();
 for(const m of largeFirst)if(old.minimum_both_obstructions.some(s=>(s&m)===s)){const word=canonical(m,A16);if(!oldWords.has(word)||m<oldWords.get(word))oldWords.set(word,m);}
 const groups=new Map();for(const m of remaining.slice().sort((a,b)=>a-b)){const w=canonical(m,H);if(!groups.has(w))groups.set(w,{size:pc(m),representative:m,masks:[],vega16_isomorphic_rep:oldWords.get(w)??null,word:w});groups.get(w).masks.push(m);}
 const iso=[...groups.values()].sort((a,b)=>a.size-b.size||a.representative-b.representative);
 return {original_signatures:masks,original_rows:H,vega13_maximal_maps:positive13,vega13_min_obstructions:min13,extra_f4_maximal_maps:positive4,combined_min_obstructions:colors,by_size:census,classes:iso};
}
const packet=compute(),sum=packet.by_size.reduce((a,r)=>a.map((x,i)=>x+r[i]),[0,0,0]);
const summary={vega13:sum[0],additional_F4:sum[1],residual:sum[2],by_size:packet.by_size,residual_classes:packet.classes.length,
 types:packet.classes.map(q=>[q.size,q.representative,q.masks.length,q.vega16_isomorphic_rep]),minimum_obstructions:packet.combined_min_obstructions.length,all_normalized_proper_colorings:packet.combined_min_obstructions.reduce((a,r)=>a+r.complete,0)};
const raw=JSON.stringify(packet,null,2)+'\n';if(process.argv.includes('--generate'))writeFileSync(file('marked-host-support-certificate.json'),raw);else if(raw!==readFileSync(file('marked-host-support-certificate.json'),'utf8'))throw Error('census artifact differs from recomputation');
console.log(JSON.stringify(summary,null,2));
